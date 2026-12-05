module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Magnanini, Giacomo Passuello, "A
   standard CLT for triangles in a class of ERGs", arXiv:2507.17484,
   https://arxiv.org/abs/2507.17484, DOI: https://doi.org/10.30757/ALEA.v23-07. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Polynomial.Basic
public import Papers.arxiv_2507_17484.PartitionPoly

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Counterexample to Complex Root-Freeness from Real-Analyticity Alone

This module formalizes Remark 4.3 of `arXiv:2507.17484v1`, proved in Lean with
standard axioms: there exists an explicit sequence of positive-coefficient polynomials
`remark43CounterexamplePoly n` of degree `maxFloorTriangles n` (`n ≥ 9`) having no roots on
`[0, ∞)` and whose scaled free energy `(1 / n^2) log P_n(e^α)` converges pointwise on all of `ℝ`
to the globally real-analytic function `(1 / 6) log(1 + e^α)`, yet complex roots `exp(i π / n)`
approach `1 = e^0` from `ℂ \ ℝ` and the second derivative at `α = 0` converges to `7 / 24` rather
than `1 / 24`.

## Main declarations

* `Papers.arxiv_2507_17484.remark43CounterexamplePoly`: explicit polynomial sequence of degree
  `maxFloorTriangles n`.
* `Papers.arxiv_2507_17484.tendsto_freeEnergy_remark43CounterexamplePoly`: pointwise convergence
  to `(1 / 6) * Real.log (1 + Real.exp α)` on all of `ℝ`.
* `Papers.arxiv_2507_17484.analyticAt_remark43LimitFreeEnergy`: global real-analyticity of the
  limiting free energy on `ℝ`.
* `Papers.arxiv_2507_17484.remark43_secondDeriv_commutation_fails`: full counterexample showing
  complex roots approaching `1` from `ℂ \ ℝ` and failure of second-derivative commutation at `0`.

## Source correspondence

* Remark 4.3: `remark43CounterexamplePoly` and
  `remark43_secondDeriv_commutation_fails`.
-/

public section

open Filter Set Polynomial
open scoped Topology

namespace Papers.arxiv_2507_17484

/-- Explicit polynomial sequence of degree `maxFloorTriangles n` (`n ≥ 9`) with positive real
constant and leading coefficients, nonnegative real coefficients, no roots on `[0, ∞)`, and a
globally real-analytic limiting free energy `(1 / 6) * log (1 + exp α)`, yet having complex roots
`exp (i π / n)` accumulating at `1 = e^0` so that second-derivative commutation fails at `α = 0`. -/
noncomputable def remark43CounterexamplePoly (n : ℕ) : Polynomial ℂ :=
  if 9 ≤ n then (1 + Polynomial.X) ^ (maxFloorTriangles n - n) * (1 + Polynomial.X ^ n) else 1

theorem remark43CounterexamplePoly_def (n : ℕ) :
    remark43CounterexamplePoly n =
      if 9 ≤ n then (1 + Polynomial.X) ^ (maxFloorTriangles n - n) * (1 + Polynomial.X ^ n)
      else 1 := by
  rfl

theorem le_maxFloorTriangles_of_nine_le {n : ℕ} (hn : 9 ≤ n) : n ≤ maxFloorTriangles n := by
  rw [maxFloorTriangles_def, Nat.le_div_iff_mul_le (by positivity)]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  have hsub1 : 9 + m - 1 = 8 + m := by omega
  have hsub2 : 9 + m - 2 = 7 + m := by omega
  rw [hsub1, hsub2]
  nlinarith

private noncomputable def remark43NatPoly (n : ℕ) : Polynomial ℕ :=
  if 9 ≤ n then (1 + Polynomial.X) ^ (maxFloorTriangles n - n) * (1 + Polynomial.X ^ n) else 1

private theorem map_remark43NatPoly (n : ℕ) :
    (remark43NatPoly n).map (Nat.castRingHom ℂ) = remark43CounterexamplePoly n := by
  dsimp [remark43NatPoly, remark43CounterexamplePoly]
  split_ifs <;> simp

theorem coeff_remark43CounterexamplePoly_im (n k : ℕ) :
    ((remark43CounterexamplePoly n).coeff k).im = 0 := by
  rw [← map_remark43NatPoly, coeff_map]; simp

theorem coeff_remark43CounterexamplePoly_re_nonneg (n k : ℕ) :
    0 ≤ ((remark43CounterexamplePoly n).coeff k).re := by
  rw [← map_remark43NatPoly, coeff_map]; simp

theorem coeff_zero_remark43CounterexamplePoly (n : ℕ) :
    (remark43CounterexamplePoly n).coeff 0 = 1 := by
  rw [coeff_zero_eq_eval_zero, remark43CounterexamplePoly]
  split_ifs with hn
  · simp [zero_pow (by omega : n ≠ 0)]
  · simp

theorem monic_remark43CounterexamplePoly {n : ℕ} (hn : 9 ≤ n) :
    (remark43CounterexamplePoly n).Monic := by
  rw [remark43CounterexamplePoly, ite_eq_left_iff.mpr fun h ↦ absurd hn h]
  have hm1 : (1 + Polynomial.X : Polynomial ℂ).Monic := by
    simpa [add_comm] using monic_X_add_C (1 : ℂ)
  have hm2 : (1 + Polynomial.X ^ n : Polynomial ℂ).Monic := by
    have hdeg : (1 + Polynomial.X ^ n : Polynomial ℂ).natDegree = n := by
      rw [add_comm, ← C_1]
      exact natDegree_X_pow_add_C
    rw [Monic, leadingCoeff, hdeg]
    simp [coeff_one, show n ≠ 0 by omega]
  exact (hm1.pow _).mul hm2

theorem natDegree_remark43CounterexamplePoly {n : ℕ} (hn : 9 ≤ n) :
    (remark43CounterexamplePoly n).natDegree = maxFloorTriangles n := by
  have hm1 : (1 + Polynomial.X : Polynomial ℂ).Monic := by
    simpa [add_comm] using monic_X_add_C (1 : ℂ)
  have hd1 : ((1 + Polynomial.X : Polynomial ℂ) ^ (maxFloorTriangles n - n)).natDegree =
      maxFloorTriangles n - n := by
    rw [hm1.natDegree_pow, show (1 + Polynomial.X : Polynomial ℂ) = X + C 1 by simp [add_comm],
      natDegree_X_add_C, mul_one]
  have hd2 : (1 + Polynomial.X ^ n : Polynomial ℂ).natDegree = n := by
    rw [add_comm, ← C_1]
    exact natDegree_X_pow_add_C
  have hm2 : (1 + Polynomial.X ^ n : Polynomial ℂ).Monic := by
    rw [Monic, leadingCoeff, hd2]; simp [coeff_one, show n ≠ 0 by omega]
  rw [remark43CounterexamplePoly, ite_eq_left_iff.mpr fun h ↦ absurd hn h,
    (hm1.pow _).natDegree_mul hm2, hd1, hd2,
    Nat.sub_add_cancel (le_maxFloorTriangles_of_nine_le hn)]

theorem coeff_top_remark43CounterexamplePoly {n : ℕ} (hn : 9 ≤ n) :
    (remark43CounterexamplePoly n).coeff (maxFloorTriangles n) = 1 := by
  rw [← natDegree_remark43CounterexamplePoly hn, ← leadingCoeff,
    monic_remark43CounterexamplePoly hn]

theorem eval_remark43CounterexamplePoly_ofReal {n : ℕ} (hn : 9 ≤ n) (x : ℝ) :
    (remark43CounterexamplePoly n).eval (x : ℂ) =
      (((1 + x) ^ (maxFloorTriangles n - n) * (1 + x ^ n) : ℝ) : ℂ) := by
  rw [remark43CounterexamplePoly, ite_eq_left_iff.mpr fun h ↦ absurd hn h]
  simp

theorem eval_remark43CounterexamplePoly_ofReal_ne_zero (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (remark43CounterexamplePoly n).eval (x : ℂ) ≠ 0 := by
  by_cases hn : 9 ≤ n
  · rw [eval_remark43CounterexamplePoly_ofReal hn, Complex.ofReal_ne_zero]
    exact (mul_pos (pow_pos (by linarith) _) (by positivity)).ne'
  · simp [remark43CounterexamplePoly, hn]

private theorem tendsto_maxFloorTriangles_div_sq :
    Tendsto (fun n : ℕ ↦ (maxFloorTriangles n : ℝ) / (n : ℝ) ^ 2) atTop (𝓝 (1 / 6)) := by
  have hinv : Tendsto (fun n : ℕ ↦ 1 / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hmain : Tendsto (fun n : ℕ ↦ (1 - 1 / (n : ℝ)) * (1 - 2 / (n : ℝ)) / 6)
      atTop (𝓝 (1 / 6)) := by
    have h1 : Tendsto (fun n : ℕ ↦ 1 - 1 / (n : ℝ)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub hinv
    have h2 : Tendsto (fun n : ℕ ↦ 1 - 2 / (n : ℝ)) atTop (𝓝 (1 - 2 * 0)) := by
      simpa [div_eq_mul_inv] using tendsto_const_nhds.sub (hinv.const_mul 2)
    simpa using (h1.mul h2).div_const (6 : ℝ)
  have hlow : Tendsto (fun n : ℕ ↦ (1 - 1 / (n : ℝ)) * (1 - 2 / (n : ℝ)) / 6 -
      (1 / (n : ℝ)) * (1 / (n : ℝ))) atTop (𝓝 (1 / 6)) := by
    simpa using hmain.sub (hinv.mul hinv)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hmain ?_ ?_
  · filter_upwards [eventually_ge_atTop 3] with n hn
    have hn_pos : (0 : ℝ) < n := by positivity
    have hlt_nat : (n - 1) * (n - 2) ≤ 6 * (maxFloorTriangles n + 1) := by
      rw [maxFloorTriangles_def]; omega
    have hlt_real : ((n : ℝ) - 1) * ((n : ℝ) - 2) ≤ 6 * ((maxFloorTriangles n : ℝ) + 1) := by
      have hcast : (((n - 1) * (n - 2) : ℕ) : ℝ) ≤ ((6 * (maxFloorTriangles n + 1) : ℕ) : ℝ) :=
        Nat.cast_le.mpr hlt_nat
      have h1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ n)]; norm_num
      have h2 : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
        rw [Nat.cast_sub (by omega : 2 ≤ n)]; norm_num
      push_cast at hcast
      rwa [h1, h2] at hcast
    have hdiv := div_le_div_of_nonneg_right hlt_real (by positivity : (0 : ℝ) ≤ 6 * (n : ℝ) ^ 2)
    have hrew1 : ((n : ℝ) - 1) * ((n : ℝ) - 2) / (6 * (n : ℝ) ^ 2) =
        (1 - 1 / (n : ℝ)) * (1 - 2 / (n : ℝ)) / 6 := by field_simp [hn_pos.ne']
    have hrew2 : 6 * ((maxFloorTriangles n : ℝ) + 1) / (6 * (n : ℝ) ^ 2) =
        (maxFloorTriangles n : ℝ) / (n : ℝ) ^ 2 + (1 / (n : ℝ)) * (1 / (n : ℝ)) := by
      field_simp [hn_pos.ne']
    linarith
  · filter_upwards [eventually_ge_atTop 3] with n hn
    have hn_pos : (0 : ℝ) < n := by positivity
    have hle_nat : 6 * maxFloorTriangles n ≤ (n - 1) * (n - 2) := by
      rw [maxFloorTriangles_def]; exact Nat.mul_div_le _ 6
    have hle_real : 6 * (maxFloorTriangles n : ℝ) ≤ ((n : ℝ) - 1) * ((n : ℝ) - 2) := by
      have hcast : ((6 * maxFloorTriangles n : ℕ) : ℝ) ≤ (((n - 1) * (n - 2) : ℕ) : ℝ) :=
        Nat.cast_le.mpr hle_nat
      have h1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ n)]; norm_num
      have h2 : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
        rw [Nat.cast_sub (by omega : 2 ≤ n)]; norm_num
      push_cast at hcast
      rwa [h1, h2] at hcast
    have hdiv := div_le_div_of_nonneg_right hle_real (by positivity : (0 : ℝ) ≤ 6 * (n : ℝ) ^ 2)
    have hrew1 : 6 * (maxFloorTriangles n : ℝ) / (6 * (n : ℝ) ^ 2) =
        (maxFloorTriangles n : ℝ) / (n : ℝ) ^ 2 := by field_simp [hn_pos.ne']
    have hrew2 : ((n : ℝ) - 1) * ((n : ℝ) - 2) / (6 * (n : ℝ) ^ 2) =
        (1 - 1 / (n : ℝ)) * (1 - 2 / (n : ℝ)) / 6 := by field_simp [hn_pos.ne']
    linarith

private theorem tendsto_sub_div_sq :
    Tendsto (fun n : ℕ ↦ ((maxFloorTriangles n - n : ℕ) : ℝ) / (n : ℝ) ^ 2) atTop (𝓝 (1 / 6)) := by
  have hsub : Tendsto (fun n : ℕ ↦ (maxFloorTriangles n : ℝ) / (n : ℝ) ^ 2 - 1 / (n : ℝ))
      atTop (𝓝 (1 / 6)) := by
    simpa using tendsto_maxFloorTriangles_div_sq.sub tendsto_one_div_atTop_nhds_zero_nat
  refine hsub.congr' ?_
  filter_upwards [eventually_ge_atTop 9] with n hn
  have hn_pos : (0 : ℝ) < n := by positivity
  rw [Nat.cast_sub (le_maxFloorTriangles_of_nine_le hn)]
  field_simp [hn_pos.ne']

/-- Pointwise convergence of the scaled finite-size free energy of `remark43CounterexamplePoly`
on all of `ℝ` to `(1 / 6) * log (1 + exp α)`. -/
theorem tendsto_freeEnergy_remark43CounterexamplePoly (α : ℝ) :
    Tendsto (fun n : ℕ ↦
      (1 / (n : ℝ) ^ 2) * Real.log ((remark43CounterexamplePoly n).eval (Real.exp α : ℂ)).re)
      atTop (𝓝 ((1 / 6 : ℝ) * Real.log (1 + Real.exp α))) := by
  have hinv : Tendsto (fun n : ℕ ↦ 1 / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hrem : Tendsto (fun n : ℕ ↦ Real.log (1 + Real.exp ((n : ℝ) * α)) / (n : ℝ) ^ 2)
      atTop (𝓝 0) := by
    have hup : Tendsto (fun n : ℕ ↦ Real.log 2 * ((1 / (n : ℝ)) * (1 / (n : ℝ))) +
        |α| * (1 / (n : ℝ))) atTop (𝓝 0) := by
      simpa using ((hinv.mul hinv).const_mul (Real.log 2)).add (hinv.const_mul |α|)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with n _
      exact div_nonneg (Real.log_nonneg (by linarith [Real.exp_pos ((n : ℝ) * α)])) (sq_nonneg _)
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < n := by positivity
      have hexp_le : 1 + Real.exp ((n : ℝ) * α) ≤ 2 * Real.exp ((n : ℝ) * |α|) := by
        have h1 : 1 ≤ Real.exp ((n : ℝ) * |α|) :=
          Real.one_le_exp (mul_nonneg (Nat.cast_nonneg n) (abs_nonneg α))
        have h2 : Real.exp ((n : ℝ) * α) ≤ Real.exp ((n : ℝ) * |α|) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_abs_self α) (Nat.cast_nonneg n))
        linarith
      have hlog_le : Real.log (1 + Real.exp ((n : ℝ) * α)) ≤ Real.log 2 + (n : ℝ) * |α| := by
        calc Real.log (1 + Real.exp ((n : ℝ) * α))
          _ ≤ Real.log (2 * Real.exp ((n : ℝ) * |α|)) :=
              Real.log_le_log (by positivity) hexp_le
          _ = Real.log 2 + (n : ℝ) * |α| := by
              rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
      calc Real.log (1 + Real.exp ((n : ℝ) * α)) / (n : ℝ) ^ 2
        _ ≤ (Real.log 2 + (n : ℝ) * |α|) / (n : ℝ) ^ 2 :=
            div_le_div_of_nonneg_right hlog_le (sq_nonneg _)
        _ = Real.log 2 * ((1 / (n : ℝ)) * (1 / (n : ℝ))) + |α| * (1 / (n : ℝ)) := by
            field_simp [hn_pos.ne']
  have hsum : Tendsto (fun n : ℕ ↦
      (((maxFloorTriangles n - n : ℕ) : ℝ) / (n : ℝ) ^ 2) * Real.log (1 + Real.exp α) +
        Real.log (1 + Real.exp ((n : ℝ) * α)) / (n : ℝ) ^ 2)
      atTop (𝓝 ((1 / 6 : ℝ) * Real.log (1 + Real.exp α))) := by
    simpa using (tendsto_sub_div_sq.mul_const (Real.log (1 + Real.exp α))).add hrem
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop 9] with n hn
  have hn_pos : (0 : ℝ) < n := by positivity
  rw [eval_remark43CounterexamplePoly_ofReal hn, Complex.ofReal_re,
    Real.log_mul (pow_pos (by positivity) _).ne' (by positivity), Real.log_pow,
    ← Real.exp_nat_mul]
  field_simp [hn_pos.ne']

/-- Holomorphic extension `w ↦ (1 / 6) * log (1 + exp w)` of the limiting free energy to the strip
`{w : ℂ | |w.im| < π}`. -/
theorem differentiableOn_remark43ComplexFreeEnergy :
    DifferentiableOn ℂ (fun w : ℂ ↦ ((1 / 6 : ℝ) : ℂ) * Complex.log (1 + Complex.exp w))
      {w : ℂ | |w.im| < Real.pi} := by
  refine (DifferentiableOn.clog (differentiableOn_const (1 : ℂ) |>.add
    Complex.differentiable_exp.differentiableOn) fun w hw ↦ ?_).const_mul _
  have hw_abs : |w.im| < Real.pi := hw
  rw [Complex.mem_slitPlane_iff]
  rcases lt_trichotomy w.im 0 with hlt | him0 | hgt
  · right
    change (1 + Complex.exp w).im ≠ 0
    rw [Complex.add_im, Complex.one_im, zero_add, Complex.exp_im]
    have hsin : Real.sin (-w.im) > 0 :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [(abs_lt.mp hw_abs).1])
    have hsin' : Real.sin w.im < 0 := by simpa [Real.sin_neg] using hsin
    exact mul_ne_zero (Real.exp_pos _).ne' hsin'.ne
  · left
    have hw_eq : w = (w.re : ℂ) := Complex.ext rfl him0
    change 0 < (1 + Complex.exp w).re
    rw [hw_eq, ← Complex.ofReal_exp, Complex.add_re, Complex.one_re, Complex.ofReal_re]
    linarith [Real.exp_pos w.re]
  · right
    change (1 + Complex.exp w).im ≠ 0
    rw [Complex.add_im, Complex.one_im, zero_add, Complex.exp_im]
    exact mul_ne_zero (Real.exp_pos _).ne'
      (Real.sin_pos_of_pos_of_lt_pi hgt (abs_lt.mp hw_abs).2).ne'

/-- Global real-analyticity of the limiting free energy `α ↦ (1 / 6) * log (1 + exp α)` on `ℝ`. -/
theorem analyticAt_remark43LimitFreeEnergy (α : ℝ) :
    AnalyticAt ℝ (fun u : ℝ ↦ (1 / 6 : ℝ) * Real.log (1 + Real.exp u)) α := by
  have hopen : IsOpen {w : ℂ | |w.im| < Real.pi} :=
    isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
  have hmem : (α : ℂ) ∈ {w : ℂ | |w.im| < Real.pi} := by simp [Real.pi_pos]
  let G (w : ℂ) : ℂ := ((1 / 6 : ℝ) : ℂ) * Complex.log (1 + Complex.exp w)
  have hG : AnalyticAt ℝ G (α : ℂ) :=
    ((differentiableOn_remark43ComplexFreeEnergy.analyticOnNhd hopen) (α : ℂ) hmem).restrictScalars
  refine ((Complex.reCLM.analyticAt _).comp (hG.comp (Complex.ofRealCLM.analyticAt α))).congr ?_
  filter_upwards with u
  change (G (u : ℂ)).re = (1 / 6 : ℝ) * Real.log (1 + Real.exp u)
  have h1 : (1 : ℂ) + Complex.exp (u : ℂ) = ((1 + Real.exp u : ℝ) : ℂ) := by
    rw [← Complex.ofReal_exp]; push_cast; rfl
  simp only [G, h1, ← Complex.ofReal_log (by positivity : (0 : ℝ) ≤ 1 + Real.exp u)]
  norm_cast

theorem isRoot_remark43CounterexamplePoly_exp_pi_div {n : ℕ} (hn : 9 ≤ n) :
    (remark43CounterexamplePoly n).eval (Complex.exp (Complex.I * Real.pi / n)) = 0 := by
  rw [remark43CounterexamplePoly, ite_eq_left_iff.mpr fun h ↦ absurd hn h]
  simp only [eval_mul, eval_pow, eval_add, eval_one, eval_X]
  have hp : Complex.exp (Complex.I * Real.pi / n) ^ n = -1 := by
    rw [← Complex.exp_nat_mul]
    have hmul : (n : ℂ) * (Complex.I * Real.pi / n) = Real.pi * Complex.I := by
      have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hn0]
    rw [hmul, Complex.exp_pi_mul_I]
  rw [hp]; ring

theorem im_exp_pi_div_pos {n : ℕ} (hn : 9 ≤ n) :
    0 < (Complex.exp (Complex.I * Real.pi / n)).im := by
  have hz : Complex.I * Real.pi / (n : ℂ) = ((Real.pi / n : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [hz, Complex.exp_mul_I, Complex.add_im, Complex.mul_im, Complex.cos_ofReal_im,
    Complex.sin_ofReal_re, Complex.sin_ofReal_im, Complex.I_re, Complex.I_im]
  have hn_pos : (0 : ℝ) < n := by positivity
  have hlt_pi : Real.pi / (n : ℝ) < Real.pi :=
    div_lt_self Real.pi_pos (by exact_mod_cast (by omega : 1 < n))
  simpa using Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos hn_pos) hlt_pi

theorem tendsto_exp_pi_div :
    Tendsto (fun n : ℕ ↦ Complex.exp (Complex.I * Real.pi / n)) atTop (𝓝 1) := by
  have h0 : Tendsto (fun n : ℕ ↦ Complex.I * Real.pi / (n : ℂ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ ((1 / (n : ℝ) : ℝ) : ℂ)) atTop (𝓝 (0 : ℂ)) :=
      (Complex.continuous_ofReal.tendsto 0).comp tendsto_one_div_atTop_nhds_zero_nat
    simpa [div_eq_mul_inv] using h1.const_mul (Complex.I * Real.pi)
  have hcexp := (Complex.continuous_exp.tendsto 0).comp h0
  simpa only [Function.comp_def, Complex.exp_zero] using hcexp

private theorem deriv_deriv_log_one_add_exp_mul_zero (c : ℝ) :
    deriv (deriv (fun α : ℝ ↦ Real.log (1 + Real.exp (c * α)))) 0 = c ^ 2 / 4 := by
  have hd1 : ∀ α : ℝ, HasDerivAt (fun u : ℝ ↦ Real.log (1 + Real.exp (c * u)))
      (c * Real.exp (c * α) / (1 + Real.exp (c * α))) α := by
    intro α
    have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (c * u)) (c * Real.exp (c * α)) α := by
      convert (Real.hasDerivAt_exp (c * α)).comp α ((hasDerivAt_id α).const_mul c) using 1
      · simp [Function.comp_def]
      · ring
    have hadd : HasDerivAt (fun u : ℝ ↦ 1 + Real.exp (c * u)) (c * Real.exp (c * α)) α := by
      convert (hasDerivAt_const α (1 : ℝ)).add hexp using 1
      simp
    convert (Real.hasDerivAt_log (by positivity : 1 + Real.exp (c * α) ≠ 0)).comp α hadd using 1
    · simp [Function.comp_def]
    · ring
  have hderiv1 : deriv (fun u : ℝ ↦ Real.log (1 + Real.exp (c * u))) =
      fun α : ℝ ↦ c * Real.exp (c * α) / (1 + Real.exp (c * α)) :=
    funext fun α ↦ (hd1 α).deriv
  rw [hderiv1]
  have hexp0 : HasDerivAt (fun u : ℝ ↦ Real.exp (c * u)) (c * Real.exp (c * 0)) 0 := by
    convert (Real.hasDerivAt_exp (c * 0)).comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_mul c) using 1
    · simp [Function.comp_def]
    · ring
  have hnum : HasDerivAt (fun u : ℝ ↦ c * Real.exp (c * u)) (c * (c * Real.exp (c * 0))) 0 :=
    hexp0.const_mul c
  have hden : HasDerivAt (fun u : ℝ ↦ 1 + Real.exp (c * u)) (c * Real.exp (c * 0)) 0 := by
    convert (hasDerivAt_const (0 : ℝ) (1 : ℝ)).add hexp0 using 1
    simp
  have hd2 := (hnum.div hden (by positivity)).deriv
  convert hd2 using 1; simp; ring

theorem deriv_deriv_remark43LimitFreeEnergy_zero :
    deriv (deriv (fun α : ℝ ↦ (1 / 6 : ℝ) * Real.log (1 + Real.exp α))) 0 = 1 / 24 := by
  have h1 : (fun α : ℝ ↦ (1 / 6 : ℝ) * Real.log (1 + Real.exp α)) =
      fun α : ℝ ↦ (1 / 6 : ℝ) * Real.log (1 + Real.exp (1 * α)) := by simp
  have hd_diff : ∀ α : ℝ, DifferentiableAt ℝ
      (fun u : ℝ ↦ Real.log (1 + Real.exp (1 * u))) α := fun α ↦
    ((differentiableAt_const (1 : ℝ)).add
      (Real.differentiable_exp.differentiableAt.comp α
        (differentiableAt_id.const_mul 1))).log (by dsimp; linarith [Real.exp_pos (1 * α)])
  have hd1 : deriv (fun α : ℝ ↦ (1 / 6 : ℝ) * Real.log (1 + Real.exp (1 * α))) =
      fun α : ℝ ↦ (1 / 6 : ℝ) * deriv (fun u : ℝ ↦ Real.log (1 + Real.exp (1 * u))) α :=
    funext fun α ↦ deriv_const_mul (1 / 6 : ℝ) (hd_diff α)
  have hd2 :
      deriv (fun α : ℝ ↦ (1 / 6 : ℝ) * deriv (fun u : ℝ ↦ Real.log (1 + Real.exp (1 * u))) α)
        0 = (1 / 6 : ℝ) * deriv (deriv (fun u : ℝ ↦ Real.log (1 + Real.exp (1 * u)))) 0 := by
    simp
  rw [h1, hd1, hd2, deriv_deriv_log_one_add_exp_mul_zero 1]
  norm_num

theorem deriv_deriv_freeEnergy_remark43CounterexamplePoly_zero {n : ℕ} (hn : 9 ≤ n) :
    deriv (deriv (fun α : ℝ ↦
      (1 / (n : ℝ) ^ 2) * Real.log ((remark43CounterexamplePoly n).eval (Real.exp α : ℂ)).re)) 0 =
      (((maxFloorTriangles n - n : ℕ) : ℝ) / 4 + (n : ℝ) ^ 2 / 4) / (n : ℝ) ^ 2 := by
  let A : ℝ := ((maxFloorTriangles n - n : ℕ) : ℝ)
  let φ (c α : ℝ) : ℝ := Real.log (1 + Real.exp (c * α))
  have hfn : (fun α : ℝ ↦
      (1 / (n : ℝ) ^ 2) * Real.log ((remark43CounterexamplePoly n).eval (Real.exp α : ℂ)).re) =
      fun α : ℝ ↦ (1 / (n : ℝ) ^ 2) * (A * φ 1 α + φ (n : ℝ) α) := by
    ext α
    rw [eval_remark43CounterexamplePoly_ofReal hn, Complex.ofReal_re,
      Real.log_mul (pow_pos (by positivity) _).ne' (by positivity), Real.log_pow,
      ← Real.exp_nat_mul]
    simp [A, φ]
  have hφ_diff1 : ∀ c α : ℝ, DifferentiableAt ℝ (φ c) α := fun c α ↦
    ((differentiableAt_const (1 : ℝ)).add
      (Real.differentiable_exp.differentiableAt.comp α
        (differentiableAt_id.const_mul c))).log (by dsimp; linarith [Real.exp_pos (c * α)])
  have hφ_deriv : ∀ c : ℝ, deriv (φ c) =
      fun α : ℝ ↦ c * Real.exp (c * α) / (1 + Real.exp (c * α)) := by
    intro c; ext α
    have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (c * u)) (c * Real.exp (c * α)) α := by
      convert (Real.hasDerivAt_exp (c * α)).comp α ((hasDerivAt_id α).const_mul c) using 1
      · simp [Function.comp_def]
      · ring
    have hadd : HasDerivAt (fun u : ℝ ↦ 1 + Real.exp (c * u)) (c * Real.exp (c * α)) α := by
      convert (hasDerivAt_const α (1 : ℝ)).add hexp using 1
      simp
    exact ((Real.hasDerivAt_log (by positivity)).comp α hadd |>.congr_deriv (by ring)).deriv
  have hφ_diff2 : ∀ c α : ℝ, DifferentiableAt ℝ (deriv (φ c)) α := by
    intro c α; rw [hφ_deriv c]
    exact ((Real.differentiable_exp.differentiableAt.comp α
      (differentiableAt_id.const_mul c)).const_mul c).div
      ((differentiableAt_const 1).add (Real.differentiable_exp.differentiableAt.comp α
        (differentiableAt_id.const_mul c))) (by positivity)
  have hd1 : deriv (fun α : ℝ ↦ (1 / (n : ℝ) ^ 2) * (A * φ 1 α + φ (n : ℝ) α)) =
      fun α : ℝ ↦ (1 / (n : ℝ) ^ 2) * (A * deriv (φ 1) α + deriv (φ (n : ℝ)) α) := by
    ext α
    have hs : deriv (fun u ↦ (1 / (n : ℝ) ^ 2) * (A * φ 1 u + φ (n : ℝ) u)) α =
        (1 / (n : ℝ) ^ 2) * deriv (fun u ↦ A * φ 1 u + φ (n : ℝ) u) α := by simp
    have ha := deriv_fun_add ((hφ_diff1 1 α).const_mul A) (hφ_diff1 (n : ℝ) α)
    have hm : deriv (fun u ↦ A * φ 1 u) α = A * deriv (φ 1) α := by simp
    rw [hs, ha, hm]
  have hd2 : deriv (fun α : ℝ ↦ (1 / (n : ℝ) ^ 2) * (A * deriv (φ 1) α + deriv (φ (n : ℝ)) α)) 0 =
      (1 / (n : ℝ) ^ 2) * (A * deriv (deriv (φ 1)) 0 + deriv (deriv (φ (n : ℝ))) 0) := by
    have hs : deriv (fun u ↦ (1 / (n : ℝ) ^ 2) * (A * deriv (φ 1) u + deriv (φ (n : ℝ)) u)) 0 =
        (1 / (n : ℝ) ^ 2) * deriv (fun u ↦ A * deriv (φ 1) u + deriv (φ (n : ℝ)) u) 0 := by simp
    have ha := deriv_fun_add ((hφ_diff2 1 0).const_mul A) (hφ_diff2 (n : ℝ) 0)
    have hm : deriv (fun u ↦ A * deriv (φ 1) u) 0 = A * deriv (deriv (φ 1)) 0 := by simp
    rw [hs, ha, hm]
  rw [hfn, hd1, hd2,
    deriv_deriv_log_one_add_exp_mul_zero 1, deriv_deriv_log_one_add_exp_mul_zero (n : ℝ)]
  dsimp [A]; ring

/-- Complete counterexample showing that real-analyticity of the limiting free energy and absence
of roots on `[0, ∞)` do not prevent complex Yang–Lee zeros from accumulating at a real parameter
value from `ℂ \ ℝ` or guarantee commutation of second derivatives (`7 / 24 ≠ 1 / 24`). -/
theorem remark43_secondDeriv_commutation_fails :
    (∀ n, 9 ≤ n → (remark43CounterexamplePoly n).natDegree = maxFloorTriangles n ∧
      (∀ k, ((remark43CounterexamplePoly n).coeff k).im = 0 ∧
        0 ≤ ((remark43CounterexamplePoly n).coeff k).re) ∧
      (remark43CounterexamplePoly n).coeff 0 = 1 ∧
      (remark43CounterexamplePoly n).coeff (maxFloorTriangles n) = 1 ∧
      (∀ x : ℝ, 0 ≤ x → (remark43CounterexamplePoly n).eval (x : ℂ) ≠ 0)) ∧
    (∀ α : ℝ,
      Tendsto (fun n : ℕ ↦
        (1 / (n : ℝ) ^ 2) * Real.log ((remark43CounterexamplePoly n).eval (Real.exp α : ℂ)).re)
        atTop (𝓝 ((1 / 6 : ℝ) * Real.log (1 + Real.exp α))) ∧
      AnalyticAt ℝ (fun u : ℝ ↦ (1 / 6 : ℝ) * Real.log (1 + Real.exp u)) α) ∧
    (∀ r > 0, ∀ᶠ n in atTop, ∃ ζ ∈ Metric.ball (1 : ℂ) r,
      0 < ζ.im ∧ (remark43CounterexamplePoly n).eval ζ = 0) ∧
    Tendsto (fun n : ℕ ↦ deriv (deriv (fun α : ℝ ↦
      (1 / (n : ℝ) ^ 2) * Real.log ((remark43CounterexamplePoly n).eval (Real.exp α : ℂ)).re)) 0)
      atTop (𝓝 (7 / 24 : ℝ)) ∧
    deriv (deriv (fun α : ℝ ↦ (1 / 6 : ℝ) * Real.log (1 + Real.exp α))) 0 = 1 / 24 ∧
    (7 / 24 : ℝ) ≠ 1 / 24 := by
  refine ⟨fun n hn ↦ ⟨natDegree_remark43CounterexamplePoly hn,
      fun k ↦ ⟨coeff_remark43CounterexamplePoly_im n k,
        coeff_remark43CounterexamplePoly_re_nonneg n k⟩,
      coeff_zero_remark43CounterexamplePoly n,
      coeff_top_remark43CounterexamplePoly hn,
      fun x hx ↦ eval_remark43CounterexamplePoly_ofReal_ne_zero n hx⟩,
    fun α ↦ ⟨tendsto_freeEnergy_remark43CounterexamplePoly α,
      analyticAt_remark43LimitFreeEnergy α⟩,
    fun r hr ↦ ?_, ?_, deriv_deriv_remark43LimitFreeEnergy_zero, by norm_num⟩
  · filter_upwards [eventually_ge_atTop 9,
      (Metric.tendsto_nhds.mp tendsto_exp_pi_div) r hr] with n hn hdist
    exact ⟨Complex.exp (Complex.I * Real.pi / n), hdist, im_exp_pi_div_pos hn,
      isRoot_remark43CounterexamplePoly_exp_pi_div hn⟩
  · have hlim : Tendsto (fun n : ℕ ↦
        (((maxFloorTriangles n - n : ℕ) : ℝ) / (n : ℝ) ^ 2) * (1 / 4) + 1 / 4)
        atTop (𝓝 ((1 / 6 : ℝ) * (1 / 4) + 1 / 4)) :=
      (tendsto_sub_div_sq.mul_const (1 / 4)).add tendsto_const_nhds
    have hval : (1 / 6 : ℝ) * (1 / 4) + 1 / 4 = 7 / 24 := by norm_num
    rw [hval] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 9] with n hn
    have hn_pos : (0 : ℝ) < n := by positivity
    rw [deriv_deriv_freeEnergy_remark43CounterexamplePoly_zero hn]
    field_simp [hn_pos.ne']

end Papers.arxiv_2507_17484
