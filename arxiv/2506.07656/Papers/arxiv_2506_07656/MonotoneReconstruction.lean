module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elishan C. Braun, Gabriella Bretti, Melania
   Di Fazio, Laura Medeghini, Mario Pezzella, "Data-Informed Mathematical Characterization of
   Absorption Properties in Artificial and Natural Porous Materials", arXiv:2506.07656,
   https://arxiv.org/abs/2506.07656, DOI: https://doi.org/10.1016/j.amc.2026.130132. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Quadrature.GaussLegendreLobatto
public import Papers.arxiv_2506_07656.SmoothMonotoneODE

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Shifted Legendre Expansion, Regularized Reconstruction, and Affine Rescaling

Formalization under standard Lean axioms of the shifted Legendre weight parameterization,
Rodrigues' formula, Parseval $L^2$ regularizer identity, unconstrained regularized least-squares
reconstruction, and nondimensional $[0, 1]$ rescaling from Section 4
(`\label{sub_sec: Data_Reconstruction}`, lines 363--433) of Elishan C. Braun, Gabriella Bretti,
Melania Di Fazio, Laura Medeghini, and Mario Pezzella, *Data-Informed Mathematical Characterization
of Absorption Properties in Artificial and Natural Porous Materials* (`arXiv:2506.07656v1`).

## Main declarations

- **Shifted Legendre expansion, Rodrigues' formula, and $L^2$ regularizer**:
  `Papers.arxiv_2506_07656.shiftedLegendreOn`,
  `Papers.arxiv_2506_07656.shiftedLegendreOn_eq_rodrigues`,
  `Papers.arxiv_2506_07656.integral_shiftedLegendreOn_mul_eq_zero`,
  `Papers.arxiv_2506_07656.integral_shiftedLegendreOn_sq`,
  `Papers.arxiv_2506_07656.legendreWeightExpansion`,
  `Papers.arxiv_2506_07656.integral_sq_legendreWeightExpansion`,
  `Papers.arxiv_2506_07656.integral_legendreWeightExpansion_sq`.
- **Regularized least-squares reconstruction, row-vector discrepancy, and global minimizer**:
  `Papers.arxiv_2506_07656.squaredDataMismatchLoss`,
  `Papers.arxiv_2506_07656.paperRowVecE1`,
  `Papers.arxiv_2506_07656.firstBasisRowVec`,
  `Papers.arxiv_2506_07656.paperLegendreReconObjective`,
  `Papers.arxiv_2506_07656.repairedLegendreReconObjective`,
  `Papers.arxiv_2506_07656.erratum2_paperLegendreReconObjective_pos`,
  `Papers.arxiv_2506_07656.continuous_repairedLegendreReconObjective`,
  `Papers.arxiv_2506_07656.coercive_le_repairedLegendreReconObjective`,
  `Papers.arxiv_2506_07656.exists_minimizer_repairedLegendreReconObjective`,
  `Papers.arxiv_2506_07656.reconstructed_mem_smoothMonotoneSpace`.
- **Nondimensional affine rescaling onto `[0, 1]`**:
  `Papers.arxiv_2506_07656.affineUnitRescale`,
  `Papers.arxiv_2506_07656.affineUnitUnscale`,
  `Papers.arxiv_2506_07656.leftInverse_affineUnitUnscale_affineUnitRescale`,
  `Papers.arxiv_2506_07656.rightInverse_affineUnitUnscale_affineUnitRescale`,
  `Papers.arxiv_2506_07656.strictMonoOn_affineUnitRescale_curve`,
  `Papers.arxiv_2506_07656.strictMonoOn_affineUnitUnscale_curve`.

## Source correspondence

Section 4 (`\label{sec: DATA_An}`, lines 350--434) of
`BBDMP.tex` (`arXiv:2506.07656v1`):

- Constrained functional problem (`\label{eq:constrained_optim_problem}`, line 351):
  `Papers.arxiv_2506_07656.squaredDataMismatchLoss`,
  `Papers.arxiv_2506_07656.repairedLegendreReconObjective_eq_loss_add_regularizer`.
- Shifted Legendre expansion and Rodrigues' formula (`\label{eq: Leg_expan}`, lines 364--367):
  `Papers.arxiv_2506_07656.shiftedLegendreOn`,
  `Papers.arxiv_2506_07656.shiftedLegendreOn_eq_rodrigues`,
  `Papers.arxiv_2506_07656.legendreWeightExpansion`.
- Unconstrained regularized least-squares problem (`\label{eq:UNconstrained_optim_problem}`,
  lines 378--386):
  `Papers.arxiv_2506_07656.integral_shiftedLegendreOn_mul_eq_zero`,
  `Papers.arxiv_2506_07656.integral_shiftedLegendreOn_sq`,
  `Papers.arxiv_2506_07656.integral_legendreWeightExpansion_sq`,
  `Papers.arxiv_2506_07656.paperLegendreReconObjective`,
  `Papers.arxiv_2506_07656.repairedLegendreReconObjective`,
  `Papers.arxiv_2506_07656.erratum2_paperLegendreReconObjective_pos`,
  `Papers.arxiv_2506_07656.exists_minimizer_repairedLegendreReconObjective`.
- Nondimensional `[0, 1]` rescaling (Remark 1, lines 431--433):
  `Papers.arxiv_2506_07656.affineUnitRescale`,
  `Papers.arxiv_2506_07656.affineUnitUnscale`,
  `Papers.arxiv_2506_07656.leftInverse_affineUnitUnscale_affineUnitRescale`,
  `Papers.arxiv_2506_07656.rightInverse_affineUnitUnscale_affineUnitRescale`,
  `Papers.arxiv_2506_07656.strictMonoOn_affineUnitRescale_curve`,
  `Papers.arxiv_2506_07656.strictMonoOn_affineUnitUnscale_curve`.

## Formalization Notes

- **Row basis vector in `\label{eq:UNconstrained_optim_problem}` (`arXiv:2506.07656v1`,
  lines 378--381)**: The unconstrained least-squares objective writes the row vector multiplying
  $\bm{F}_w^M(\tau_i; \bm{c}) = [f(\tau_i), f'(\tau_i)]^T$ as $\bm{e}_1 = [0, 1]$, which extracts
  the derivative component $f'(\tau_i)$ instead of the reconstructed imbibition value $f(\tau_i)$
  selected by $[1, 0]$. On any noiseless affine imbibition curve $Q(t) = q_0 + v_0 t$ with
  $v_0 > 0$ and $q_0 \neq v_0$,
  `Papers.arxiv_2506_07656.erratum2_paperLegendreReconObjective_pos` proves $Q \in \mathcal{F}$
  and the repaired objective (`Papers.arxiv_2506_07656.firstBasisRowVec`, `![1, 0]`) vanishes at
  $\bm{c} = 0$, whereas `Papers.arxiv_2506_07656.paperLegendreReconObjective` is bounded below by
  $(q_0 - v_0)^2 > 0$ across all $\bm{c} \in \mathbb{R}^{M+1}$.
-/

public section

open scoped Matrix Polynomial

namespace Papers.arxiv_2506_07656

/-! ### Private polynomial and integration-by-parts helpers -/

private theorem poly_eval_continuous (p : ℝ[X]) : Continuous fun x : ℝ ↦ p.eval x :=
  continuous_iff_continuousAt.mpr fun x ↦ (p.hasDerivAt x).continuousAt

private theorem iteratedDeriv_poly_eval_mul (k : ℕ) (c : ℝ) (p : ℝ[X]) :
    iteratedDeriv k (fun s : ℝ ↦ p.eval (c * s)) =
      fun s ↦ c ^ k * (Polynomial.derivative^[k] p).eval (c * s) := by
  induction k generalizing p with
  | zero => ext s; simp
  | succ k ih =>
    rw [iteratedDeriv_succ, ih]; ext s
    set q : ℝ[X] := Polynomial.derivative^[k] p
    have hq : HasDerivAt (fun u : ℝ ↦ q.eval (c * u)) (q.derivative.eval (c * s) * c) s :=
      (q.hasDerivAt (c * s)).comp s (by simpa using (hasDerivAt_id s).const_mul c)
    have hcomp : HasDerivAt (fun u : ℝ ↦ c ^ k * q.eval (c * u))
        (c ^ (k + 1) * q.derivative.eval (c * s)) s := by
      simpa only [pow_succ, mul_assoc, mul_comm c (q.derivative.eval (c * s))] using
        hq.const_mul (c ^ k)
    rw [hcomp.deriv, Function.iterate_succ_apply']

private theorem eval_iterate_derivative_rodrigues_endpoints {n k : ℕ} (hk : k < n) :
    (Polynomial.derivative^[k] (Polynomial.X ^ n * (1 - Polynomial.X : ℝ[X]) ^ n)).eval 0 = 0 ∧
      (Polynomial.derivative^[k]
        (Polynomial.X ^ n * (1 - Polynomial.X : ℝ[X]) ^ n)).eval 1 = 0 := by
  have hpos : n - k ≠ 0 := by omega
  obtain ⟨r₀, hr₀⟩ := Polynomial.pow_sub_dvd_iterate_derivative_of_pow_dvd k
    (dvd_mul_right (Polynomial.X ^ n) ((1 - Polynomial.X : ℝ[X]) ^ n))
  obtain ⟨r₁, hr₁⟩ := Polynomial.pow_sub_dvd_iterate_derivative_of_pow_dvd k
    (dvd_mul_left ((1 - Polynomial.X : ℝ[X]) ^ n) (Polynomial.X ^ n))
  exact ⟨by simp [hr₀, zero_pow hpos], by simp [hr₁, zero_pow hpos]⟩

private theorem integral_poly_derivative_mul_eq_neg {u v : ℝ[X]}
    (hu0 : u.eval 0 = 0) (hu1 : u.eval 1 = 0) :
    ∫ x in (0 : ℝ)..1, u.derivative.eval x * v.eval x =
      -∫ x in (0 : ℝ)..1, u.eval x * v.derivative.eval x := by
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := (0 : ℝ)) (b := 1)
    (u := fun x ↦ v.eval x) (u' := fun x ↦ v.derivative.eval x)
    (v := fun x ↦ u.eval x) (v' := fun x ↦ u.derivative.eval x)
    (fun x _ ↦ v.hasDerivAt x) (fun x _ ↦ u.hasDerivAt x)
    ((poly_eval_continuous v.derivative).intervalIntegrable _ _)
    ((poly_eval_continuous u.derivative).intervalIntegrable _ _)
  simp only [hu0, hu1, mul_zero, sub_self, zero_sub] at hibp
  simp_rw [mul_comm (u.derivative.eval _), hibp, mul_comm (v.derivative.eval _)]

private theorem integral_iterate_derivative_rodrigues_mul (n : ℕ) :
    ∀ k ≤ n, ∀ q : ℝ[X],
      ∫ x in (0 : ℝ)..1,
          (Polynomial.derivative^[n] (Polynomial.X ^ n * (1 - Polynomial.X) ^ n)).eval x *
            q.eval x =
        (-1 : ℝ) ^ k * ∫ x in (0 : ℝ)..1,
          (Polynomial.derivative^[n - k] (Polynomial.X ^ n * (1 - Polynomial.X) ^ n)).eval x *
            (Polynomial.derivative^[k] q).eval x
  | 0, _, q => by simp
  | k + 1, hk, q => by
    rw [integral_iterate_derivative_rodrigues_mul n k (Nat.le_of_succ_le hk) q]
    obtain ⟨h0, h1⟩ := eval_iterate_derivative_rodrigues_endpoints (show n - (k + 1) < n by omega)
    rw [show n - k = (n - (k + 1)) + 1 by omega, Function.iterate_succ_apply',
      integral_poly_derivative_mul_eq_neg h0 h1,
      ← Function.iterate_succ_apply' Polynomial.derivative k q]
    ring

private theorem hasDerivAt_pow_div_succ (a : ℕ) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ y ^ (a + 1) / ((a + 1 : ℕ) : ℝ)) (x ^ a) x := by
  have ha1 : ((a + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero a)
  simpa only [Nat.add_sub_cancel, mul_div_cancel_left₀ _ ha1] using
    (hasDerivAt_pow (a + 1) x).div_const ((a + 1 : ℕ) : ℝ)

private theorem integral_pow_mul_one_sub_pow (a b : ℕ) :
    ∫ x in (0 : ℝ)..1, x ^ a * (1 - x) ^ b =
      ((a.factorial : ℝ) * (b.factorial : ℝ)) / ((a + b + 1).factorial : ℝ) := by
  induction b generalizing a with
  | zero =>
    simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, add_zero]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
      (f := fun y : ℝ ↦ y ^ (a + 1) / ((a + 1 : ℕ) : ℝ)) (f' := fun y : ℝ ↦ y ^ a)
      (fun x _ ↦ hasDerivAt_pow_div_succ a x) ((Continuous.intervalIntegrable (by fun_prop)) _ _),
      one_pow, zero_pow (Nat.succ_ne_zero a), zero_div, sub_zero, Nat.factorial_succ, Nat.cast_mul]
    field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a)]
  | succ b ih =>
    have hu_deriv : ∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ (1 - y) ^ (b + 1))
        (-(((b + 1 : ℕ) : ℝ) * (1 - x) ^ b)) x := fun x ↦ by
      have hsub : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) x := by
        simpa using (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id x)
      simpa only [Nat.add_sub_cancel, mul_comm _ (-1 : ℝ), neg_one_mul] using hsub.fun_pow (b + 1)
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := (0 : ℝ)) (b := 1)
      (u := fun x : ℝ ↦ (1 - x) ^ (b + 1)) (u' := fun x : ℝ ↦ -(((b + 1 : ℕ) : ℝ) * (1 - x) ^ b))
      (v := fun x : ℝ ↦ x ^ (a + 1) / ((a + 1 : ℕ) : ℝ)) (v' := fun x : ℝ ↦ x ^ a)
      (fun x _ ↦ hu_deriv x) (fun x _ ↦ hasDerivAt_pow_div_succ a x)
      ((Continuous.intervalIntegrable (by fun_prop)) _ _)
      ((Continuous.intervalIntegrable (by fun_prop)) _ _)
    simp only [sub_self, zero_pow (Nat.succ_ne_zero b), zero_mul, zero_pow (Nat.succ_ne_zero a),
      zero_div, mul_zero, zero_sub] at hibp
    have hlhs : ∫ x in (0 : ℝ)..1, x ^ a * (1 - x) ^ (b + 1) =
        ∫ x in (0 : ℝ)..1, (1 - x) ^ (b + 1) * x ^ a := by simp_rw [mul_comm]
    have hrhs : -∫ x in (0 : ℝ)..1,
          -(((b + 1 : ℕ) : ℝ) * (1 - x) ^ b) * (x ^ (a + 1) / ((a + 1 : ℕ) : ℝ)) =
        (((b + 1 : ℕ) : ℝ) / ((a + 1 : ℕ) : ℝ)) * ∫ x in (0 : ℝ)..1, x ^ (a + 1) * (1 - x) ^ b := by
      rw [← intervalIntegral.integral_neg, ← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun _ _ ↦ by ring
    rw [hlhs, hibp, hrhs, ih (a + 1), show a + 1 + b + 1 = a + (b + 1) + 1 by omega,
      Nat.factorial_succ a, Nat.factorial_succ b]
    push_cast
    field_simp [Nat.cast_ne_zero.mpr (Nat.succ_ne_zero a),
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (a + (b + 1) + 1))]

private theorem integral_shiftedLegendreReal_sq (n : ℕ) :
    ∫ x in (0 : ℝ)..1, (Quadrature.shiftedLegendreReal n).eval x ^ 2 = 1 / (2 * (n : ℝ) + 1) := by
  have hfac_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hPn_deg : (Polynomial.derivative^[n] (Quadrature.shiftedLegendreReal n)).natDegree = 0 := by
    have hle := Polynomial.natDegree_iterate_derivative (Quadrature.shiftedLegendreReal n) n
    rw [Quadrature.natDegree_shiftedLegendreReal, Nat.sub_self] at hle
    exact Nat.eq_zero_of_le_zero hle
  have hPn_coeff : (Polynomial.derivative^[n] (Quadrature.shiftedLegendreReal n)).coeff 0 =
      (n.factorial : ℝ) * (-1 : ℝ) ^ n * ((2 * n).choose n : ℝ) := by
    rw [Polynomial.coeff_iterate_derivative, zero_add, Nat.descFactorial_self,
      Quadrature.shiftedLegendreReal_def, Polynomial.coeff_map, Polynomial.coeff_shiftedLegendre,
      Nat.choose_self, ← two_mul]
    simp only [Nat.cast_one, mul_one, nsmul_eq_mul, eq_intCast, Int.cast_mul, Int.cast_pow,
      Int.cast_neg, Int.cast_one, Int.cast_natCast]; ring
  set P : ℝ[X] := Quadrature.shiftedLegendreReal n
  have hPn_eval : ∀ x : ℝ, (Polynomial.derivative^[n] P).eval x =
      (n.factorial : ℝ) * (-1 : ℝ) ^ n * ((2 * n).choose n : ℝ) := fun x ↦ by
    rw [Polynomial.eq_C_of_natDegree_eq_zero hPn_deg, Polynomial.eval_C, hPn_coeff]
  refine mul_left_cancel₀ hfac_ne ?_
  rw [← intervalIntegral.integral_const_mul]
  have hrod : ∀ x : ℝ, (n.factorial : ℝ) * P.eval x ^ 2 =
      (Polynomial.derivative^[n] (Polynomial.X ^ n * (1 - Polynomial.X) ^ n)).eval x * P.eval x :=
    fun x ↦ by
      have hx := congrArg (Polynomial.eval x) (Quadrature.factorial_mul_shiftedLegendreReal_eq n)
      simp only [Polynomial.eval_mul, Polynomial.eval_C] at hx; rw [sq, ← mul_assoc, hx]
  simp_rw [hrod]
  rw [integral_iterate_derivative_rodrigues_mul n n le_rfl P, Nat.sub_self,
    Function.iterate_zero_apply]
  have hQeval : ∀ x : ℝ,
      (Polynomial.X ^ n * (1 - Polynomial.X : ℝ[X]) ^ n).eval x *
        (Polynomial.derivative^[n] P).eval x =
      ((n.factorial : ℝ) * (-1 : ℝ) ^ n * ((2 * n).choose n : ℝ)) * (x ^ n * (1 - x) ^ n) :=
    fun x ↦ by
      rw [hPn_eval x]
      simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
        Polynomial.eval_one, Polynomial.eval_X]; ring
  simp_rw [hQeval]
  rw [intervalIntegral.integral_const_mul, integral_pow_mul_one_sub_pow n n]
  have hchoose : ((2 * n).choose n : ℝ) * ((n.factorial : ℝ) * (n.factorial : ℝ)) =
      ((2 * n).factorial : ℝ) := by
    have hc := Nat.add_choose_mul_factorial_mul_factorial n n
    rw [← two_mul] at hc
    exact_mod_cast (by rw [← mul_assoc, hc] :
      (2 * n).choose n * (n.factorial * n.factorial) = (2 * n).factorial)
  have hsign : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  have h2n_fac : ((2 * n).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * n))
  have h2n1 : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
  rw [show n + n + 1 = 2 * n + 1 by omega, Nat.factorial_succ (2 * n)]
  push_cast
  calc (-1 : ℝ) ^ n * (((n.factorial : ℝ) * (-1 : ℝ) ^ n * ((2 * n).choose n : ℝ)) *
          ((n.factorial : ℝ) * (n.factorial : ℝ) /
            ((2 * (n : ℝ) + 1) * ((2 * n).factorial : ℝ))))
      = (n.factorial : ℝ) * ((-1 : ℝ) ^ n * (-1 : ℝ) ^ n) *
          ((((2 * n).choose n : ℝ) * ((n.factorial : ℝ) * (n.factorial : ℝ))) /
            ((2 * (n : ℝ) + 1) * ((2 * n).factorial : ℝ))) := by ring
    _ = (n.factorial : ℝ) * 1 * (((2 * n).factorial : ℝ) /
          ((2 * (n : ℝ) + 1) * ((2 * n).factorial : ℝ))) := by rw [hsign, hchoose]
    _ = (n.factorial : ℝ) * (1 / (2 * (n : ℝ) + 1)) := by field_simp [h2n_fac, h2n1]

/-! ### 1. Shifted Legendre Expansion, Rodrigues' Formula, and $L^2$ Regularizer -/

/-- The `n`-th shifted Legendre polynomial rescaled onto `[0, endTime]`, evaluated at `t`. -/
noncomputable def shiftedLegendreOn (endTime : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  (Quadrature.shiftedLegendreReal n).eval (t / endTime)

theorem shiftedLegendreOn_def (endTime : ℝ) (n : ℕ) (t : ℝ) :
    shiftedLegendreOn endTime n t = (Quadrature.shiftedLegendreReal n).eval (t / endTime) := by
  unfold shiftedLegendreOn; rfl

@[simp, grind =]
theorem shiftedLegendreOn_zero (endTime t : ℝ) : shiftedLegendreOn endTime 0 t = 1 := by
  rw [shiftedLegendreOn_def, Quadrature.shiftedLegendreReal_def]; simp [Polynomial.shiftedLegendre]

/-- Every shifted Legendre basis function `shiftedLegendreOn endTime n` is continuous on `ℝ`. -/
theorem continuous_shiftedLegendreOn (endTime : ℝ) (n : ℕ) :
    Continuous (shiftedLegendreOn endTime n) :=
  (poly_eval_continuous (Quadrature.shiftedLegendreReal n)).comp (continuous_id.div_const endTime)

/-- Rodrigues' formula for the shifted Legendre polynomial on `[0, endTime]` (`0 < endTime`):
`P_n^{[0, T]}(t) = (1 / (n! * T^n)) * d^n/dt^n [(T - t)^n * t^n]`. -/
theorem shiftedLegendreOn_eq_rodrigues {endTime : ℝ} (hT : 0 < endTime) (n : ℕ) (t : ℝ) :
    shiftedLegendreOn endTime n t =
      (1 / ((n.factorial : ℝ) * endTime ^ n)) *
        iteratedDeriv n (fun s ↦ (endTime - s) ^ n * s ^ n) t := by
  set R : ℝ[X] := Polynomial.C (endTime ^ (2 * n)) * (Polynomial.X ^ n * (1 - Polynomial.X) ^ n)
  have hT_ne : endTime ≠ 0 := hT.ne'
  have hfac_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hfun : (fun s : ℝ ↦ (endTime - s) ^ n * s ^ n) = fun s : ℝ ↦ R.eval (endTime⁻¹ * s) := by
    ext s
    simp only [R, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_one, Polynomial.eval_X]
    have h1 : endTime * (endTime⁻¹ * s) = s := mul_inv_cancel_left₀ hT_ne s
    calc (endTime - s) ^ n * s ^ n
        = (endTime * (1 - endTime⁻¹ * s)) ^ n * (endTime * (endTime⁻¹ * s)) ^ n := by
          rw [mul_sub, mul_one, h1]
      _ = endTime ^ (2 * n) * ((endTime⁻¹ * s) ^ n * (1 - endTime⁻¹ * s) ^ n) := by
          rw [mul_pow, mul_pow, two_mul, pow_add]; ring
  rw [hfun, iteratedDeriv_poly_eval_mul]
  dsimp only
  rw [show Polynomial.derivative^[n] R =
      Polynomial.C (endTime ^ (2 * n)) *
        (Polynomial.C (n.factorial : ℝ) * Quadrature.shiftedLegendreReal n) by
    rw [Polynomial.iterate_derivative_C_mul, Quadrature.factorial_mul_shiftedLegendreReal_eq]]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, inv_mul_eq_div endTime t,
    ← shiftedLegendreOn_def]
  have hpow : endTime ^ (2 * n) * (endTime⁻¹) ^ n = endTime ^ n := by
    rw [two_mul, pow_add, inv_pow, mul_assoc, mul_inv_cancel₀ (pow_ne_zero n hT_ne), mul_one]
  calc shiftedLegendreOn endTime n t
      = (1 / ((n.factorial : ℝ) * endTime ^ n)) *
          ((endTime ^ (2 * n) * (endTime⁻¹) ^ n) *
            ((n.factorial : ℝ) * shiftedLegendreOn endTime n t)) := by
          rw [hpow]; field_simp [hfac_ne, pow_ne_zero n hT_ne]
    _ = (1 / ((n.factorial : ℝ) * endTime ^ n)) *
          ((endTime⁻¹) ^ n * (endTime ^ (2 * n) *
            ((n.factorial : ℝ) * shiftedLegendreOn endTime n t))) := by ring

/-- Distinct shifted Legendre polynomials on `[0, endTime]` (`0 < endTime`) are orthogonal in
`L^2([0, endTime])`. -/
theorem integral_shiftedLegendreOn_mul_eq_zero {endTime : ℝ} (hT : 0 < endTime) {m n : ℕ}
    (hmn : m ≠ n) :
    ∫ t in 0..endTime, shiftedLegendreOn endTime m t * shiftedLegendreOn endTime n t = 0 := by
  have hT_ne : endTime ≠ 0 := hT.ne'
  have hsub : (fun t : ℝ ↦ shiftedLegendreOn endTime m t * shiftedLegendreOn endTime n t) =
      fun t : ℝ ↦ ((Quadrature.shiftedLegendreReal m).eval (endTime⁻¹ * t) *
        (Quadrature.shiftedLegendreReal n).eval (endTime⁻¹ * t)) := by
    ext t; simp [shiftedLegendreOn_def, div_eq_inv_mul]
  rw [hsub, intervalIntegral.integral_comp_mul_left
      (f := fun x ↦ (Quadrature.shiftedLegendreReal m).eval x *
        (Quadrature.shiftedLegendreReal n).eval x) (inv_ne_zero hT_ne),
    mul_zero, inv_mul_cancel₀ hT_ne, inv_inv]
  have hortho : ∫ x in (0 : ℝ)..1,
      (Quadrature.shiftedLegendreReal m).eval x *
        (Quadrature.shiftedLegendreReal n).eval x = 0 := by
    rcases lt_trichotomy m n with hlt | rfl | hgt
    · simp_rw [mul_comm ((Quadrature.shiftedLegendreReal m).eval _)]
      exact Quadrature.integral_shiftedLegendreReal_mul_eq_zero
        (by rwa [Quadrature.natDegree_shiftedLegendreReal])
    · exact absurd rfl hmn
    · exact Quadrature.integral_shiftedLegendreReal_mul_eq_zero
        (by rwa [Quadrature.natDegree_shiftedLegendreReal])
  simp [hortho]

/-- Squared `L^2` norm of the `n`-th shifted Legendre polynomial on `[0, endTime]` (`0 < endTime`):
`∫ t in 0..endTime, (shiftedLegendreOn endTime n t) ^ 2 = endTime / (2 * n + 1)`. -/
theorem integral_shiftedLegendreOn_sq {endTime : ℝ} (hT : 0 < endTime) (n : ℕ) :
    ∫ t in 0..endTime, (shiftedLegendreOn endTime n t) ^ 2 = endTime / (2 * (n : ℝ) + 1) := by
  have hT_ne : endTime ≠ 0 := hT.ne'
  have hsub : (fun t : ℝ ↦ (shiftedLegendreOn endTime n t) ^ 2) =
      fun t : ℝ ↦ (Quadrature.shiftedLegendreReal n).eval (endTime⁻¹ * t) ^ 2 := by
    ext t; simp [shiftedLegendreOn_def, div_eq_inv_mul]
  rw [hsub, intervalIntegral.integral_comp_mul_left
      (f := fun x ↦ (Quadrature.shiftedLegendreReal n).eval x ^ 2) (inv_ne_zero hT_ne),
    mul_zero, inv_mul_cancel₀ hT_ne, inv_inv, smul_eq_mul, integral_shiftedLegendreReal_sq,
    mul_one_div]

/-- Truncated shifted Legendre expansion `∑ n : Fin (M + 1), c n * shiftedLegendreOn endTime n.1 t`
parameterizing the Ramsay logarithmic-derivative weight on `[0, endTime]`. -/
noncomputable def legendreWeightExpansion (endTime : ℝ) {M : ℕ} (c : Fin (M + 1) → ℝ) (t : ℝ) :
    ℝ := ∑ n : Fin (M + 1), c n * shiftedLegendreOn endTime n.1 t

theorem legendreWeightExpansion_def (endTime : ℝ) {M : ℕ} (c : Fin (M + 1) → ℝ) (t : ℝ) :
    legendreWeightExpansion endTime c t =
      ∑ n : Fin (M + 1), c n * shiftedLegendreOn endTime n.1 t := by
  unfold legendreWeightExpansion; rfl

@[simp, grind =]
theorem legendreWeightExpansion_zero_coeff (endTime : ℝ) (M : ℕ) (t : ℝ) :
    legendreWeightExpansion endTime (0 : Fin (M + 1) → ℝ) t = 0 := by
  simp [legendreWeightExpansion_def]

/-- Every truncated shifted Legendre weight expansion is continuous on `ℝ`. -/
theorem continuous_legendreWeightExpansion (endTime : ℝ) {M : ℕ} (c : Fin (M + 1) → ℝ) :
    Continuous (legendreWeightExpansion endTime c) :=
  continuous_finsetSum _ fun n _ ↦ continuous_const.mul (continuous_shiftedLegendreOn endTime n.1)

/-- Every truncated shifted Legendre weight expansion is continuous on `[0, endTime]`. -/
theorem continuousOn_legendreWeightExpansion (endTime : ℝ) {M : ℕ} (c : Fin (M + 1) → ℝ) :
    ContinuousOn (legendreWeightExpansion endTime c) (Set.Icc 0 endTime) :=
  (continuous_legendreWeightExpansion endTime c).continuousOn

/-- Parseval identity for a truncated shifted Legendre expansion on `[0, endTime]` (`0 < endTime`):
`∫ t in 0..endTime, |w^M(t)|^2 = endTime * ∑ n, c_n^2 / (2n + 1)`. -/
theorem integral_sq_legendreWeightExpansion {endTime : ℝ} (hT : 0 < endTime) {M : ℕ}
    (c : Fin (M + 1) → ℝ) :
    ∫ t in 0..endTime, |legendreWeightExpansion endTime c t| ^ 2 =
      endTime * ∑ n : Fin (M + 1), (c n) ^ 2 / (2 * (n.1 : ℝ) + 1) := by
  have hexpand : ∀ t : ℝ, |legendreWeightExpansion endTime c t| ^ 2 =
      ∑ m : Fin (M + 1), ∑ n : Fin (M + 1),
        (c m * c n) * (shiftedLegendreOn endTime m.1 t * shiftedLegendreOn endTime n.1 t) := by
    intro t; rw [sq_abs, sq, legendreWeightExpansion_def, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [hexpand]
  rw [intervalIntegral.integral_finsetSum]
  · calc ∑ m : Fin (M + 1), ∫ t in 0..endTime, ∑ n : Fin (M + 1),
            (c m * c n) * (shiftedLegendreOn endTime m.1 t * shiftedLegendreOn endTime n.1 t)
        = ∑ m : Fin (M + 1), ∑ n : Fin (M + 1), (c m * c n) *
            ∫ t in 0..endTime, shiftedLegendreOn endTime m.1 t * shiftedLegendreOn endTime n.1 t :=
          Finset.sum_congr rfl fun m _ ↦ by
            rw [intervalIntegral.integral_finsetSum]
            · exact Finset.sum_congr rfl fun _ _ ↦ intervalIntegral.integral_const_mul _ _
            · exact fun n _ ↦ (continuous_const.mul ((continuous_shiftedLegendreOn endTime m.1).mul
                (continuous_shiftedLegendreOn endTime n.1))).intervalIntegrable _ _
      _ = ∑ m : Fin (M + 1), endTime * ((c m) ^ 2 / (2 * (m.1 : ℝ) + 1)) :=
          Finset.sum_congr rfl fun m _ ↦ by
            rw [Finset.sum_eq_single m]
            · simp_rw [← sq]; rw [integral_shiftedLegendreOn_sq hT m.1]; ring
            · intro n _ hnm
              rw [integral_shiftedLegendreOn_mul_eq_zero hT (Fin.val_ne_of_ne hnm.symm), mul_zero]
            · exact fun hm ↦ absurd (Finset.mem_univ m) hm
      _ = endTime * ∑ n : Fin (M + 1), (c n) ^ 2 / (2 * (n.1 : ℝ) + 1) :=
          (Finset.mul_sum _ _ _).symm
  · exact fun m _ ↦ (continuous_finsetSum _ fun n _ ↦ continuous_const.mul
      ((continuous_shiftedLegendreOn endTime m.1).mul
        (continuous_shiftedLegendreOn endTime n.1))).intervalIntegrable _ _

/-- Closed-form orthogonal Legendre identity for the weighted `L^2` regularizer on `[0, endTime]`
(`0 < endTime`):
`regWeight * ∫ t in 0..endTime, |w^M(t)|^2 = regWeight * endTime * ∑ n, c_n^2 / (2n + 1)`. -/
theorem integral_legendreWeightExpansion_sq {endTime : ℝ} (hT : 0 < endTime) (regWeight : ℝ)
    {M : ℕ} (c : Fin (M + 1) → ℝ) :
    regWeight * ∫ t in 0..endTime, |legendreWeightExpansion endTime c t| ^ 2 =
      regWeight * endTime * ∑ n : Fin (M + 1), (c n) ^ 2 / (2 * (n.1 : ℝ) + 1) := by
  rw [integral_sq_legendreWeightExpansion hT c, mul_assoc]

/-! ### 2. Unconstrained Regularized Objective, Row-Vector Discrepancy, and Global Minimizer -/

/-- Squared Euclidean data-mismatch loss `∑ i, |qData i - f (tau i)|^2` for the functional
constrained reconstruction problem over `smoothMonotoneSpace endTime`. -/
def squaredDataMismatchLoss {N : ℕ} (tau qData : Fin (N + 1) → ℝ) (f : ℝ → ℝ) : ℝ :=
  ∑ i : Fin (N + 1), |qData i - f (tau i)| ^ 2

theorem squaredDataMismatchLoss_def {N : ℕ} (tau qData : Fin (N + 1) → ℝ) (f : ℝ → ℝ) :
    squaredDataMismatchLoss tau qData f = ∑ i : Fin (N + 1), |qData i - f (tau i)| ^ 2 := by
  unfold squaredDataMismatchLoss; rfl

/-- The squared data-mismatch loss is non-negative for all candidate curves `f`. -/
theorem squaredDataMismatchLoss_nonneg {N : ℕ} (tau qData : Fin (N + 1) → ℝ) (f : ℝ → ℝ) :
    0 ≤ squaredDataMismatchLoss tau qData f := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- The literal row vector `![0, 1]` printed in the unconstrained optimization display, which
extracts the second (derivative) component of the two-dimensional state vector. -/
def paperRowVecE1 : Fin 2 → ℝ := ![0, 1]

theorem paperRowVecE1_def : paperRowVecE1 = ![0, 1] := by unfold paperRowVecE1; rfl
@[simp, grind =] theorem paperRowVecE1_zero : paperRowVecE1 0 = 0 := by simp [paperRowVecE1_def]
@[simp, grind =] theorem paperRowVecE1_one : paperRowVecE1 1 = 1 := by simp [paperRowVecE1_def]

/-- Dot product against `paperRowVecE1` extracts the second coordinate `v 1`. -/
@[grind =]
theorem dotProduct_paperRowVecE1 (v : Fin 2 → ℝ) : dotProduct paperRowVecE1 v = v 1 := by
  simp [paperRowVecE1_def, dotProduct, Fin.sum_univ_two]

/-- The first standard basis row vector `![1, 0]`, which extracts the reconstructed imbibition
profile component `F(t)_0 = f(t)` from `F(t) = ![f(t), f'(t)]`. -/
def firstBasisRowVec : Fin 2 → ℝ := ![1, 0]

theorem firstBasisRowVec_def : firstBasisRowVec = ![1, 0] := by unfold firstBasisRowVec; rfl
@[simp, grind =] theorem firstBasisRowVec_zero : firstBasisRowVec 0 = 1 := by
  simp [firstBasisRowVec_def]
@[simp, grind =] theorem firstBasisRowVec_one : firstBasisRowVec 1 = 0 := by
  simp [firstBasisRowVec_def]

/-- Dot product against `firstBasisRowVec` extracts the first coordinate `v 0`. -/
@[grind =]
theorem dotProduct_firstBasisRowVec (v : Fin 2 → ℝ) : dotProduct firstBasisRowVec v = v 0 := by
  simp [firstBasisRowVec_def, dotProduct, Fin.sum_univ_two]

/-- Unconstrained Legendre reconstruction objective written literally with `paperRowVecE1 = ![0, 1]`
selecting the derivative component of `ramsayExactTrajectory`. -/
noncomputable def paperLegendreReconObjective (endTime regWeight : ℝ) {M N : ℕ}
    (tau qData : Fin (N + 1) → ℝ) (initVec : Fin 2 → ℝ) (c : Fin (M + 1) → ℝ) : ℝ :=
  (∑ i : Fin (N + 1),
    |qData i - dotProduct paperRowVecE1
      (ramsayExactTrajectory (legendreWeightExpansion endTime c) initVec (tau i))| ^ 2) +
  regWeight * ∫ t in 0..endTime, |legendreWeightExpansion endTime c t| ^ 2

theorem paperLegendreReconObjective_def (endTime regWeight : ℝ) {M N : ℕ}
    (tau qData : Fin (N + 1) → ℝ) (initVec : Fin 2 → ℝ) (c : Fin (M + 1) → ℝ) :
    paperLegendreReconObjective endTime regWeight tau qData initVec c =
      (∑ i : Fin (N + 1),
        |qData i - dotProduct paperRowVecE1
          (ramsayExactTrajectory (legendreWeightExpansion endTime c) initVec (tau i))| ^ 2) +
      regWeight * ∫ t in 0..endTime, |legendreWeightExpansion endTime c t| ^ 2 := by
  unfold paperLegendreReconObjective; rfl

/-- Repaired unconstrained Legendre reconstruction objective using `firstBasisRowVec = ![1, 0]` to
compare `qData i` against the reconstructed imbibition value `F(tau i)_0`. -/
noncomputable def repairedLegendreReconObjective (endTime regWeight : ℝ) {M N : ℕ}
    (tau qData : Fin (N + 1) → ℝ) (initVec : Fin 2 → ℝ) (c : Fin (M + 1) → ℝ) : ℝ :=
  (∑ i : Fin (N + 1),
    |qData i - dotProduct firstBasisRowVec
      (ramsayExactTrajectory (legendreWeightExpansion endTime c) initVec (tau i))| ^ 2) +
  regWeight * ∫ t in 0..endTime, |legendreWeightExpansion endTime c t| ^ 2

theorem repairedLegendreReconObjective_def (endTime regWeight : ℝ) {M N : ℕ}
    (tau qData : Fin (N + 1) → ℝ) (initVec : Fin 2 → ℝ) (c : Fin (M + 1) → ℝ) :
    repairedLegendreReconObjective endTime regWeight tau qData initVec c =
      (∑ i : Fin (N + 1),
        |qData i - dotProduct firstBasisRowVec
          (ramsayExactTrajectory (legendreWeightExpansion endTime c) initVec (tau i))| ^ 2) +
      regWeight * ∫ t in 0..endTime, |legendreWeightExpansion endTime c t| ^ 2 := by
  unfold repairedLegendreReconObjective; rfl

/-- Decomposition of `repairedLegendreReconObjective` into `squaredDataMismatchLoss` on the first
trajectory component plus the integral `L^2` regularizer. -/
theorem repairedLegendreReconObjective_eq_loss_add_regularizer (endTime regWeight : ℝ) {M N : ℕ}
    (tau qData : Fin (N + 1) → ℝ) (initVec : Fin 2 → ℝ) (c : Fin (M + 1) → ℝ) :
    repairedLegendreReconObjective endTime regWeight tau qData initVec c =
      squaredDataMismatchLoss tau qData
        (fun t ↦ ramsayExactTrajectory (legendreWeightExpansion endTime c) initVec t 0) +
      regWeight * ∫ t in 0..endTime, |legendreWeightExpansion endTime c t| ^ 2 := by
  simp [repairedLegendreReconObjective_def, squaredDataMismatchLoss_def]

/-- Spectral evaluation of `paperLegendreReconObjective` on `[0, endTime]` (`0 < endTime`) via the
orthogonal Legendre `L^2` regularizer sum. -/
theorem paperLegendreReconObjective_eq_sum_regularizer {endTime : ℝ} (hT : 0 < endTime)
    (regWeight : ℝ) {M N : ℕ} (tau qData : Fin (N + 1) → ℝ) (initVec : Fin 2 → ℝ)
    (c : Fin (M + 1) → ℝ) :
    paperLegendreReconObjective endTime regWeight tau qData initVec c =
      (∑ i : Fin (N + 1),
        |qData i - dotProduct paperRowVecE1
          (ramsayExactTrajectory (legendreWeightExpansion endTime c) initVec (tau i))| ^ 2) +
      regWeight * endTime * ∑ n : Fin (M + 1), (c n) ^ 2 / (2 * (n.1 : ℝ) + 1) := by
  rw [paperLegendreReconObjective_def, integral_legendreWeightExpansion_sq hT]

/-- Spectral evaluation of `repairedLegendreReconObjective` on `[0, endTime]` (`0 < endTime`) via
the orthogonal Legendre `L^2` regularizer sum. -/
theorem repairedLegendreReconObjective_eq_sum_regularizer {endTime : ℝ} (hT : 0 < endTime)
    (regWeight : ℝ) {M N : ℕ} (tau qData : Fin (N + 1) → ℝ) (initVec : Fin 2 → ℝ)
    (c : Fin (M + 1) → ℝ) :
    repairedLegendreReconObjective endTime regWeight tau qData initVec c =
      (∑ i : Fin (N + 1),
        |qData i -
          ramsayExactTrajectory (legendreWeightExpansion endTime c) initVec (tau i) 0| ^ 2) +
      regWeight * endTime * ∑ n : Fin (M + 1), (c n) ^ 2 / (2 * (n.1 : ℝ) + 1) := by
  rw [repairedLegendreReconObjective_def, integral_legendreWeightExpansion_sq hT]
  simp

/-- On any strictly increasing observation grid `tau : Fin (N + 1) → ℝ` (`1 ≤ N`, `tau 0 = 0`,
`tau i ∈ [0, endTime]`) with noiseless affine imbibition observations `qData i = q0 + v0 * tau i`
(`0 < v0`, `q0 ≠ v0`) and finite-difference initial state
`initVec = ramsayCauchyInit (qData 0) (qData 1) (tau 0) (tau 1)`:
(1) the true affine imbibition curve belongs to `smoothMonotoneSpace endTime`;
(2) `repairedLegendreReconObjective` achieves exact zero loss at `c = 0`;
(3) `paperLegendreReconObjective` is bounded below by `(q0 - v0) ^ 2 > 0` for every coefficient
vector `c : Fin (M + 1) → ℝ`. -/
theorem erratum2_paperLegendreReconObjective_pos {endTime regWeight : ℝ} (hT : 0 < endTime)
    (hreg : 0 < regWeight) (M : ℕ) {N : ℕ} (hN : 1 ≤ N) {tau qData : Fin (N + 1) → ℝ}
    (htau_mono : StrictMono tau) (htau0 : tau 0 = 0)
    (htau_mem : ∀ i : Fin (N + 1), tau i ∈ Set.Icc 0 endTime) {q0 v0 : ℝ} (hv0 : 0 < v0)
    (hqv : q0 ≠ v0) (hqData : ∀ i : Fin (N + 1), qData i = q0 + v0 * tau i)
    {initVec : Fin 2 → ℝ}
    (hinit : initVec = ramsayCauchyInit (qData 0) (qData 1) (tau 0) (tau 1)) :
    (fun t ↦ q0 + v0 * t) ∈ smoothMonotoneSpace endTime ∧
    repairedLegendreReconObjective endTime regWeight tau qData initVec (0 : Fin (M + 1) → ℝ) = 0 ∧
    0 < (q0 - v0) ^ 2 ∧
    ∀ c : Fin (M + 1) → ℝ,
      (q0 - v0) ^ 2 ≤ paperLegendreReconObjective endTime regWeight tau qData initVec c := by
  have h01 : (0 : Fin (N + 1)) < (1 : Fin (N + 1)) := by
    change (0 : Fin (N + 1)).1 < (1 : Fin (N + 1)).1
    rw [Fin.val_zero, Fin.val_one', Nat.mod_eq_of_lt (by omega)]; exact Nat.zero_lt_one
  have htau_diff : tau 1 - tau 0 ≠ 0 := sub_ne_zero.mpr (htau_mono h01).ne'
  have hinit0 : initVec 0 = q0 := by
    rw [hinit, ramsayCauchyInit_zero, hqData 0, htau0, mul_zero, add_zero]
  have hinit1 : initVec 1 = v0 := by
    rw [hinit, ramsayCauchyInit_one, hqData 1, hqData 0,
      show q0 + v0 * tau 1 - (q0 + v0 * tau 0) = v0 * (tau 1 - tau 0) by ring,
      mul_div_cancel_right₀ v0 htau_diff]
  refine ⟨affine_mem_smoothMonotoneSpace hT q0 hv0, ?_, sq_pos_of_ne_zero (sub_ne_zero.mpr hqv), ?_⟩
  · set c0 : Fin (M + 1) → ℝ := 0
    set F : ℝ → Fin 2 → ℝ := fun t ↦ ![q0 + v0 * t, v0]
    have hF0 : F 0 = initVec := by ext j; fin_cases j <;> simp [F, hinit0, hinit1]
    have hF_ode : ∀ t ∈ Set.Icc 0 endTime,
        HasDerivWithinAt F (ramsaySystemMatrix (legendreWeightExpansion endTime c0 t) *ᵥ F t)
          (Set.Icc 0 endTime) t := fun t _ ↦ hasDerivWithinAt_pi.mpr fun j ↦ by
      fin_cases j
      · simp only [Fin.zero_eta, Matrix.cons_val_zero, ramsaySystemMatrix_mulVec_zero,
          Matrix.cons_val_one, F]
        simpa using ((hasDerivWithinAt_id t (Set.Icc 0 endTime)).const_mul v0).const_add q0
      · simp only [Fin.mk_one, Matrix.cons_val_one, ramsaySystemMatrix_mulVec_one, c0,
          legendreWeightExpansion_zero_coeff, zero_mul, F]
        exact hasDerivWithinAt_const t (Set.Icc 0 endTime) v0
    have heq := eqOn_ramsayExactTrajectory_of_cauchy_solution hT
      (continuousOn_legendreWeightExpansion endTime c0) hF0 hF_ode
    rw [repairedLegendreReconObjective_eq_sum_regularizer hT]
    have hsum0 : ∑ i : Fin (N + 1),
        |qData i -
          ramsayExactTrajectory (legendreWeightExpansion endTime c0) initVec (tau i) 0| ^ 2 = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        have hi := congrFun (heq (htau_mem i)) 0
        simp only [F, Matrix.cons_val_zero] at hi
        rw [← hi, hqData i, sub_self, abs_zero, zero_pow (by decide)]
    rw [hsum0, zero_add]; simp [c0]
  · intro c
    rw [paperLegendreReconObjective_eq_sum_regularizer hT]
    have h0 : |qData 0 - dotProduct paperRowVecE1
        (ramsayExactTrajectory (legendreWeightExpansion endTime c) initVec (tau 0))| ^ 2 =
        (q0 - v0) ^ 2 := by
      rw [hqData 0, htau0, mul_zero, add_zero, ramsayExactTrajectory_at_zero,
        dotProduct_paperRowVecE1, hinit1, sq_abs]
    have hterm0 := h0 ▸ Finset.single_le_sum
      (f := fun i : Fin (N + 1) ↦ |qData i - dotProduct paperRowVecE1
        (ramsayExactTrajectory (legendreWeightExpansion endTime c) initVec (tau i))| ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ (0 : Fin (N + 1)))
    have hreg_nonneg : 0 ≤
        regWeight * endTime * ∑ n : Fin (M + 1), (c n) ^ 2 / (2 * (n.1 : ℝ) + 1) :=
      mul_nonneg (mul_nonneg hreg.le hT.le)
        (Finset.sum_nonneg fun _ _ ↦ div_nonneg (sq_nonneg _) (by positivity))
    linarith

private theorem continuous_legendreWeightExpansion_uncurry (endTime : ℝ) (M : ℕ) :
    Continuous (fun p : (Fin (M + 1) → ℝ) × ℝ ↦ legendreWeightExpansion endTime p.1 p.2) :=
  continuous_finsetSum _ fun n _ ↦
    ((continuous_apply n).comp continuous_fst).mul
      ((continuous_shiftedLegendreOn endTime n.1).comp continuous_snd)

private theorem continuous_ramsayExactTrajectory_legendre (endTime : ℝ) (M : ℕ)
    (initVec : Fin 2 → ℝ) (t : ℝ) :
    Continuous (fun c : Fin (M + 1) → ℝ ↦
      ramsayExactTrajectory (legendreWeightExpansion endTime c) initVec t) := by
  have hexp_uncurry : Continuous (fun p : (Fin (M + 1) → ℝ) × ℝ ↦
      Real.exp (∫ u in 0..p.2, legendreWeightExpansion endTime p.1 u)) :=
    Real.continuous_exp.comp
      (intervalIntegral.continuous_parametric_primitive_of_continuous
        (f := fun (c : Fin (M + 1) → ℝ) (u : ℝ) ↦ legendreWeightExpansion endTime c u)
        (continuous_legendreWeightExpansion_uncurry endTime M))
  have hint : Continuous (fun c : Fin (M + 1) → ℝ ↦
      ∫ s in 0..t, Real.exp (∫ u in 0..s, legendreWeightExpansion endTime c u)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (c : Fin (M + 1) → ℝ) (s : ℝ) ↦
        Real.exp (∫ u in 0..s, legendreWeightExpansion endTime c u)) hexp_uncurry 0 t
  refine continuous_pi fun j ↦ ?_
  fin_cases j
  · simp only [Fin.zero_eta, ramsayExactTrajectory_apply_zero]
    exact continuous_const.add (continuous_const.mul hint)
  · simp only [Fin.mk_one, ramsayExactTrajectory_apply_one]
    exact continuous_const.mul (hexp_uncurry.comp (continuous_id.prodMk continuous_const))

private theorem continuous_regularizer_integral (endTime : ℝ) (M : ℕ) :
    Continuous (fun c : Fin (M + 1) → ℝ ↦
      ∫ t in 0..endTime, |legendreWeightExpansion endTime c t| ^ 2) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun (c : Fin (M + 1) → ℝ) (t : ℝ) ↦ |legendreWeightExpansion endTime c t| ^ 2)
    ((continuous_pow 2).comp
      (continuous_abs.comp (continuous_legendreWeightExpansion_uncurry endTime M))) 0 endTime

/-- Continuity of `paperLegendreReconObjective` with respect to the Legendre coefficient vector
`c : Fin (M + 1) → ℝ`. -/
theorem continuous_paperLegendreReconObjective (endTime regWeight : ℝ) {M N : ℕ}
    (tau qData : Fin (N + 1) → ℝ) (initVec : Fin 2 → ℝ) :
    Continuous (paperLegendreReconObjective endTime regWeight (M := M) tau qData initVec) := by
  refine (continuous_finsetSum _ fun i _ ↦ ?_).add
    (continuous_const.mul (continuous_regularizer_integral endTime M))
  have htraj := continuous_ramsayExactTrajectory_legendre endTime M initVec (tau i)
  simp only [dotProduct_paperRowVecE1]
  fun_prop

/-- Continuity of `repairedLegendreReconObjective` with respect to the Legendre coefficient vector
`c : Fin (M + 1) → ℝ`. -/
theorem continuous_repairedLegendreReconObjective (endTime regWeight : ℝ) {M N : ℕ}
    (tau qData : Fin (N + 1) → ℝ) (initVec : Fin 2 → ℝ) :
    Continuous (repairedLegendreReconObjective endTime regWeight (M := M) tau qData initVec) := by
  refine (continuous_finsetSum _ fun i _ ↦ ?_).add
    (continuous_const.mul (continuous_regularizer_integral endTime M))
  have htraj := continuous_ramsayExactTrajectory_legendre endTime M initVec (tau i)
  simp only [dotProduct_firstBasisRowVec]
  fun_prop

/-- Quadratic coercivity lower bound for `repairedLegendreReconObjective` when `0 < endTime` and
`0 < regWeight`:
`(regWeight * endTime / (2 * M + 1)) * ∑ n, (c n) ^ 2 ≤ repairedLegendreReconObjective ... c`. -/
theorem coercive_le_repairedLegendreReconObjective {endTime regWeight : ℝ} (hT : 0 < endTime)
    (hreg : 0 < regWeight) {M N : ℕ} (tau qData : Fin (N + 1) → ℝ) (initVec : Fin 2 → ℝ)
    (c : Fin (M + 1) → ℝ) :
    (regWeight * endTime / (2 * (M : ℝ) + 1)) * ∑ n : Fin (M + 1), (c n) ^ 2 ≤
      repairedLegendreReconObjective endTime regWeight tau qData initVec c := by
  rw [repairedLegendreReconObjective_eq_sum_regularizer hT]
  have hloss_nonneg : 0 ≤ ∑ i : Fin (N + 1),
      |qData i -
        ramsayExactTrajectory (legendreWeightExpansion endTime c) initVec (tau i) 0| ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsum_le : ∑ n : Fin (M + 1), (c n) ^ 2 / (2 * (M : ℝ) + 1) ≤
      ∑ n : Fin (M + 1), (c n) ^ 2 / (2 * (n.1 : ℝ) + 1) :=
    Finset.sum_le_sum fun n _ ↦ by
      have hn_le : (n.1 : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr (Nat.lt_succ_iff.mp n.2)
      exact div_le_div_of_nonneg_left (sq_nonneg (c n)) (by positivity) (by linarith)
  have hrew : (regWeight * endTime / (2 * (M : ℝ) + 1)) * ∑ n : Fin (M + 1), (c n) ^ 2 =
      regWeight * endTime * ∑ n : Fin (M + 1), (c n) ^ 2 / (2 * (M : ℝ) + 1) := by
    rw [div_eq_mul_inv, mul_assoc, Finset.mul_sum]
    exact congrArg ((regWeight * endTime) * ·) (Finset.sum_congr rfl fun _ _ ↦ by ring)
  have hreg_le := mul_le_mul_of_nonneg_left hsum_le (mul_nonneg hreg.le hT.le)
  linarith

/-- Global minimizer existence for `repairedLegendreReconObjective` over `Fin (M + 1) → ℝ` whenever
`0 < endTime` and `0 < regWeight`. -/
theorem exists_minimizer_repairedLegendreReconObjective {endTime regWeight : ℝ} (hT : 0 < endTime)
    (hreg : 0 < regWeight) {M N : ℕ} (tau qData : Fin (N + 1) → ℝ) (initVec : Fin 2 → ℝ) :
    ∃ cStar : Fin (M + 1) → ℝ,
      IsMinOn (repairedLegendreReconObjective endTime regWeight tau qData initVec) Set.univ
        cStar := by
  set J : (Fin (M + 1) → ℝ) → ℝ :=
    repairedLegendreReconObjective endTime regWeight (M := M) tau qData initVec
  set α : ℝ := regWeight * endTime / (2 * (M : ℝ) + 1)
  have hα : 0 < α := div_pos (mul_pos hreg hT) (by positivity)
  have hJ0_nonneg : 0 ≤ J 0 := by
    simpa [J, α] using
      coercive_le_repairedLegendreReconObjective hT hreg tau qData initVec (0 : Fin (M + 1) → ℝ)
  set R : ℝ := Real.sqrt (J 0 / α)
  have hR_nonneg : 0 ≤ R := Real.sqrt_nonneg _
  set K : Set (Fin (M + 1) → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc (-R) R
  have h0_mem : (0 : Fin (M + 1) → ℝ) ∈ K := fun _ _ ↦ ⟨neg_nonpos.mpr hR_nonneg, hR_nonneg⟩
  obtain ⟨cStar, -, hcStar_min⟩ := (isCompact_univ_pi fun _ ↦ isCompact_Icc).exists_isMinOn
    ⟨0, h0_mem⟩ (continuous_repairedLegendreReconObjective endTime regWeight tau qData initVec
      |>.continuousOn)
  refine ⟨cStar, fun c _ ↦ ?_⟩
  by_cases hc : c ∈ K
  · exact hcStar_min hc
  · have hex : ∃ n : Fin (M + 1), R < |c n| := by
      by_contra hall; push Not at hall; exact hc fun n _ ↦ abs_le.mp (hall n)
    obtain ⟨n, hn⟩ := hex
    have hlt_sq : R ^ 2 < (c n) ^ 2 := by
      have habs : R ^ 2 < |c n| ^ 2 := sq_lt_sq.mpr (by rwa [abs_of_nonneg hR_nonneg, abs_abs])
      rwa [sq_abs] at habs
    have hle_sum : (c n) ^ 2 ≤ ∑ m : Fin (M + 1), (c m) ^ 2 :=
      Finset.single_le_sum (fun m _ ↦ sq_nonneg (c m)) (Finset.mem_univ n)
    have hJ0_lt : J 0 < α * ∑ m : Fin (M + 1), (c m) ^ 2 := by
      calc J 0 = α * (J 0 / α) := (mul_div_cancel₀ (J 0) hα.ne').symm
        _ = α * R ^ 2 := by rw [Real.sq_sqrt (div_nonneg hJ0_nonneg hα.le)]
        _ < α * ∑ m : Fin (M + 1), (c m) ^ 2 := mul_lt_mul_of_pos_left (hlt_sq.trans_le hle_sum) hα
    exact (hcStar_min h0_mem).trans
      (hJ0_lt.trans_le (coercive_le_repairedLegendreReconObjective hT hreg tau qData initVec c)).le

/-- Whenever `0 < endTime` and `0 < initVec 1`, the reconstructed imbibition curve generated by any
Legendre coefficient vector `c : Fin (M + 1) → ℝ` (in particular any global minimizer `cStar` of
`repairedLegendreReconObjective`) belongs to `smoothMonotoneSpace endTime`. -/
theorem reconstructed_mem_smoothMonotoneSpace {endTime : ℝ} (hT : 0 < endTime) {M : ℕ}
    (c : Fin (M + 1) → ℝ) {initVec : Fin 2 → ℝ} (hinit : 0 < initVec 1) :
    (fun t ↦ ramsayExactTrajectory (legendreWeightExpansion endTime c) initVec t 0) ∈
      smoothMonotoneSpace endTime :=
  ramsayExactTrajectory_zero_mem_smoothMonotoneSpace hT
    (continuousOn_legendreWeightExpansion endTime c) hinit

/-! ### 3. Nondimensional Affine Rescaling onto `[0, 1]` -/

/-- Nondimensional affine rescaling `(x - lo) / (hi - lo)` mapping `[lo, hi]` onto `[0, 1]`. -/
noncomputable def affineUnitRescale (lo hi x : ℝ) : ℝ := (x - lo) / (hi - lo)

theorem affineUnitRescale_def (lo hi x : ℝ) :
    affineUnitRescale lo hi x = (x - lo) / (hi - lo) := by
  unfold affineUnitRescale; rfl

/-- Dimensional affine unscaling `lo + (hi - lo) * u` mapping `[0, 1]` back onto `[lo, hi]`. -/
def affineUnitUnscale (lo hi u : ℝ) : ℝ := lo + (hi - lo) * u

theorem affineUnitUnscale_def (lo hi u : ℝ) :
    affineUnitUnscale lo hi u = lo + (hi - lo) * u := by
  unfold affineUnitUnscale; rfl

@[simp, grind =]
theorem affineUnitRescale_left_end (lo hi : ℝ) : affineUnitRescale lo hi lo = 0 := by
  simp [affineUnitRescale_def]

@[simp, grind =]
theorem affineUnitRescale_right_end {lo hi : ℝ} (h : lo < hi) : affineUnitRescale lo hi hi = 1 :=
  div_self (sub_ne_zero.mpr h.ne')

@[simp, grind =]
theorem affineUnitUnscale_zero (lo hi : ℝ) : affineUnitUnscale lo hi 0 = lo := by
  simp [affineUnitUnscale_def]

@[simp, grind =]
theorem affineUnitUnscale_one (lo hi : ℝ) : affineUnitUnscale lo hi 1 = hi := by
  simp [affineUnitUnscale_def]

/-- `affineUnitUnscale lo hi` is a left inverse of `affineUnitRescale lo hi` whenever `lo < hi`. -/
theorem leftInverse_affineUnitUnscale_affineUnitRescale {lo hi : ℝ} (h : lo < hi) :
    Function.LeftInverse (affineUnitUnscale lo hi) (affineUnitRescale lo hi) := fun x ↦ by
  rw [affineUnitUnscale_def, affineUnitRescale_def, mul_div_cancel₀ _ (sub_ne_zero.mpr h.ne'),
    add_sub_cancel]

/-- `affineUnitUnscale lo hi` is a right inverse of `affineUnitRescale lo hi` whenever `lo < hi`. -/
theorem rightInverse_affineUnitUnscale_affineUnitRescale {lo hi : ℝ} (h : lo < hi) :
    Function.RightInverse (affineUnitUnscale lo hi) (affineUnitRescale lo hi) := fun u ↦ by
  rw [affineUnitRescale_def, affineUnitUnscale_def, add_sub_cancel_left,
    mul_div_cancel_left₀ u (sub_ne_zero.mpr h.ne')]

/-- `affineUnitRescale lo hi` is strictly increasing on `ℝ` whenever `lo < hi`. -/
theorem strictMono_affineUnitRescale {lo hi : ℝ} (h : lo < hi) :
    StrictMono (affineUnitRescale lo hi) := fun _ _ hab ↦
  div_lt_div_of_pos_right (sub_lt_sub_right hab lo) (sub_pos.mpr h)

/-- `affineUnitUnscale lo hi` is strictly increasing on `ℝ` whenever `lo < hi`. -/
theorem strictMono_affineUnitUnscale {lo hi : ℝ} (h : lo < hi) :
    StrictMono (affineUnitUnscale lo hi) := fun a b hab ↦ by
  rw [affineUnitUnscale_def, affineUnitUnscale_def]
  linarith [mul_lt_mul_of_pos_left hab (sub_pos.mpr h)]

/-- For `lo < hi`, `affineUnitRescale lo hi x ∈ [0, 1]` holds if and only if `x ∈ [lo, hi]`. -/
theorem affineUnitRescale_mem_Icc_iff {lo hi x : ℝ} (h : lo < hi) :
    affineUnitRescale lo hi x ∈ Set.Icc 0 1 ↔ x ∈ Set.Icc lo hi := by
  have hpos : 0 < hi - lo := sub_pos.mpr h
  rw [affineUnitRescale_def, Set.mem_Icc, Set.mem_Icc, div_nonneg_iff]
  constructor
  · rintro ⟨⟨hx0, _⟩ | ⟨_, hbad⟩, hx1⟩
    · exact ⟨sub_nonneg.mp hx0, by linarith [(div_le_one hpos).mp hx1]⟩
    · linarith
  · rintro ⟨hlo, hhi⟩
    exact ⟨Or.inl ⟨sub_nonneg.mpr hlo, hpos.le⟩, (div_le_one hpos).mpr (by linarith)⟩

/-- For `lo < hi`, `affineUnitUnscale lo hi u ∈ [lo, hi]` holds if and only if `u ∈ [0, 1]`. -/
theorem affineUnitUnscale_mem_Icc_iff {lo hi u : ℝ} (h : lo < hi) :
    affineUnitUnscale lo hi u ∈ Set.Icc lo hi ↔ u ∈ Set.Icc 0 1 := by
  have hpos : 0 < hi - lo := sub_pos.mpr h
  rw [affineUnitUnscale_def, Set.mem_Icc, Set.mem_Icc]
  constructor
  · rintro ⟨hlo, hhi⟩
    exact ⟨nonneg_of_mul_nonneg_right (by linarith) hpos,
      le_of_mul_le_mul_left (by linarith : (hi - lo) * u ≤ (hi - lo) * 1) hpos⟩
  · rintro ⟨hu0, hu1⟩
    exact ⟨le_add_of_nonneg_right (mul_nonneg hpos.le hu0),
      by linarith [mul_le_mul_of_nonneg_left hu1 hpos.le]⟩

/-- Nondimensionalizing a strictly increasing curve `f` on `[tLo, tHi]` (`tLo < tHi`, `qLo < qHi`)
onto `[0, 1]` preserves strict monotonicity on `[0, 1]`. -/
theorem strictMonoOn_affineUnitRescale_curve {tLo tHi qLo qHi : ℝ} (ht : tLo < tHi)
    (hq : qLo < qHi) {f : ℝ → ℝ} (hf : StrictMonoOn f (Set.Icc tLo tHi)) :
    StrictMonoOn (fun u ↦ affineUnitRescale qLo qHi (f (affineUnitUnscale tLo tHi u)))
      (Set.Icc 0 1) := fun _ ha _ hb hab ↦
  strictMono_affineUnitRescale hq (hf ((affineUnitUnscale_mem_Icc_iff ht).mpr ha)
    ((affineUnitUnscale_mem_Icc_iff ht).mpr hb) (strictMono_affineUnitUnscale ht hab))

/-- Mapping a strictly increasing nondimensional reconstructed curve `g` on `[0, 1]` back to
dimensional coordinates on `[tLo, tHi]` (`tLo < tHi`, `qLo < qHi`) preserves strict monotonicity
on `[tLo, tHi]`. -/
theorem strictMonoOn_affineUnitUnscale_curve {tLo tHi qLo qHi : ℝ} (ht : tLo < tHi)
    (hq : qLo < qHi) {g : ℝ → ℝ} (hg : StrictMonoOn g (Set.Icc 0 1)) :
    StrictMonoOn (fun t ↦ affineUnitUnscale qLo qHi (g (affineUnitRescale tLo tHi t)))
      (Set.Icc tLo tHi) := fun _ ha _ hb hab ↦
  strictMono_affineUnitUnscale hq (hg ((affineUnitRescale_mem_Icc_iff ht).mpr ha)
    ((affineUnitRescale_mem_Icc_iff ht).mpr hb) (strictMono_affineUnitRescale ht hab))

end Papers.arxiv_2506_07656
