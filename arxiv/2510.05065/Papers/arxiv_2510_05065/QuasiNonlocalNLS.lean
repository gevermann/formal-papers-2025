module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kumar Abhinav, Partha Guha, Indranil
   Mukherjee, "Quasi-integrability from PT-symmetry", arXiv:2510.05065 (v1),
   https://arxiv.org/abs/2510.05065. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_05065.IntroConservation

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Quasi-Nonlocal NLS and Nonlocal AB-KdV Systems (Subsection 2.2)

Formalizes the nonlocal NLS and Alice–Bob (AB) KdV results in Subsection 2.2 (`E73`, `E74`,
`E75`, `NEq4`, `NEq5`) of `arXiv:2510.05065v1`.

## Main declarations

- `ptScalar_quasiNonlocalNLSResidual`, `isPTEvenScalar_anomaly_of_quasiNonlocalNLS_ptEven`:
  $\mathcal{PT}$-covariance of the quasi-nonlocal NLS equation (`E73`).
- `deriv_t_nonlocalNLSCharge1_density`, `integral_Icc_nonlocalNLSAnomaly1`,
  `integral_Icc_nonlocalNLSAnomaly2`, `deriv_t_nonlocalNLSCharge3_true_density`,
  `e74_e75_nonlocalNLS_errata_counterexample`: exact time variations of the first three
  quasi-nonlocal NLS charges and counterexample/repair for `E74`–`E75`.
- `nonlocalNLSOneSoliton_not_ptEven`, `nonlocalNLSOneSoliton_not_ptOdd`,
  `isPTEvenReal_nonlocalABKdVMultiSoliton`: lack of definite $\mathcal{PT}$-symmetry for the
  nonlocal NLS 1-soliton (`NEq4`) and $\mathcal{PT}$-evenness of the nonlocal AB-KdV
  multi-soliton (`NEq5`).

## Source correspondence

- `MS_arxiv_Final.tex` (`arXiv:2510.05065v1`), Subsection 2.2
  (`\label{Se2}`, lines 287–316, equations `E73`–`E75`, `NEq4`, `NEq5`).

## Formalization notes

- In `E75` line 2, $\frac{dQ^2_d}{dt}$ is printed as $4 \int dx\, \mathrm{Re}(q_{d,x}^*(x,t)
  \mathcal{Y}(-x,t))$ instead of $4 \int dx\, \mathrm{Im}(q_{d,x}^*(x,t)\mathcal{Y}(-x,t))$.
- In `E74` line 3 and `E75` line 3, $Q_d^3 = \int dx\,(q_{d,x}(x,t)q_{d,x}^*(-x,t) -
  \sigma q_d^2(x,t)q_d^{*2}(-x,t))$ has nonlinear coefficient $-\sigma$ instead of $+\sigma/2$
  and prefactor $+2$ instead of $-2$ in $\frac{dQ^3_d}{dt}$.
-/

namespace Papers.arxiv_2510_05065

open Complex MeasureTheory intervalIntegral

public section

/-! ### Local calculus helpers -/

private lemma deriv_star {f : ℝ → ℂ} {x : ℝ} (hf : DifferentiableAt ℝ f x) :
    deriv (fun y : ℝ ↦ star (f y)) x = star (deriv f x) :=
  hf.hasDerivAt.star.deriv

private lemma differentiableAt_star {f : ℝ → ℂ} {x : ℝ} (hf : DifferentiableAt ℝ f x) :
    DifferentiableAt ℝ (fun y : ℝ ↦ star (f y)) x :=
  hf.hasDerivAt.star.differentiableAt

private lemma deriv_star_neg_apply {f : ℝ → ℂ} {x : ℝ} (hf : DifferentiableAt ℝ f (-x)) :
    deriv (fun y : ℝ ↦ star (f (-y))) x = -star (deriv f (-x)) := by
  have hneg : HasDerivAt (fun y : ℝ ↦ -y) (-1 : ℝ) x := hasDerivAt_neg x
  have h1 : HasDerivAt (fun y : ℝ ↦ f (-y)) ((-1 : ℝ) • deriv f (-x)) x :=
    hf.hasDerivAt.scomp x hneg
  rw [h1.star.deriv]
  simp

private lemma differentiableAt_star_neg {f : ℝ → ℂ} {x : ℝ} (hf : DifferentiableAt ℝ f (-x)) :
    DifferentiableAt ℝ (fun y : ℝ ↦ star (f (-y))) x := by
  have hneg : HasDerivAt (fun y : ℝ ↦ -y) (-1 : ℝ) x := hasDerivAt_neg x
  exact (hf.hasDerivAt.scomp x hneg).star.differentiableAt

private lemma intervalIntegrable_star {f : ℝ → ℂ} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) :
    IntervalIntegrable (fun x ↦ star (f x)) volume a b :=
  ⟨Complex.conjCLE.toContinuousLinearMap.integrable_comp hf.1,
    Complex.conjCLE.toContinuousLinearMap.integrable_comp hf.2⟩

private lemma intervalIntegrable_comp_neg {f : ℝ → ℂ} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) :
    IntervalIntegrable (fun x ↦ f (-x)) volume (-b) (-a) := by
  have h := hf.comp_mul_left (c := (-1 : ℝ))
  simpa [div_neg, div_one, neg_mul, one_mul] using h.symm

private lemma two_im_eq_I_mul_sub (z : ℂ) :
    ((2 * Complex.im z : ℝ) : ℂ) = I * (star z - z) := by
  apply Complex.ext
  · simp [two_mul]
  · simp

/-! ### $\mathcal{PT}$-covariance of the quasi-nonlocal NLS equation (`E73`) -/

/-- The quasi-nonlocal NLS residual is covariant under $\mathcal{PT}$-conjugation (`E73`). -/
theorem ptScalar_quasiNonlocalNLSResidual (sigma : ℝ) (q Y : ℝ → ℝ → ℂ) (x t : ℝ) :
    ptScalar (quasiNonlocalNLSResidual sigma q Y) x t =
      quasiNonlocalNLSResidual sigma (ptScalar q) (ptScalar Y) x t := by
  rw [ptScalar_apply, quasiNonlocalNLSResidual_def, quasiNonlocalNLSResidual_def,
    deriv_t_ptScalar_uncond, iteratedDeriv_x_ptScalar_uncond]
  have hpow : (-1 : ℂ) ^ 2 = 1 := by norm_num
  simp only [ptScalar_apply, neg_neg, star_sub, star_mul, Complex.star_def, Complex.conj_I,
    Complex.conj_ofReal, hpow]
  ring

/-- In the symmetric phase $q_d^{\mathcal{PT}} = q_d$, any solution of the quasi-nonlocal NLS
equation forces $\mathcal{Y}^{\mathcal{PT}} = \mathcal{Y}$ (`E73`). -/
theorem isPTEvenScalar_anomaly_of_quasiNonlocalNLS_ptEven {sigma : ℝ} {q Y : ℝ → ℝ → ℂ}
    (hres : ∀ x t : ℝ, quasiNonlocalNLSResidual sigma q Y x t = 0)
    (hq_even : IsPTEvenScalar q) :
    IsPTEvenScalar Y := by
  intro x t
  have hpt_q : ptScalar q = q := funext fun y ↦ funext (hq_even y)
  have hpt_res : ptScalar (quasiNonlocalNLSResidual sigma q Y) x t = 0 := by
    simp [ptScalar_apply, hres (-x) (-t)]
  rw [ptScalar_quasiNonlocalNLSResidual, hpt_q, quasiNonlocalNLSResidual_def] at hpt_res
  have h0 := hres x t
  rw [quasiNonlocalNLSResidual_def] at h0
  linear_combination h0 - hpt_res

/-! ### Quasi-nonlocal NLS charge variations (`E74`, `E75`) and discrepancy repair -/

/-- Local density time-derivative identity for the first quasi-nonlocal NLS charge (`E74`, `E75`
line 1). -/
theorem deriv_t_nonlocalNLSCharge1_density {sigma : ℝ} {q Y : ℝ → ℝ → ℂ} {x t : ℝ}
    (hres : ∀ y : ℝ, quasiNonlocalNLSResidual sigma q Y y t = 0)
    (hq_t : ∀ y : ℝ, DifferentiableAt ℝ (fun s ↦ q y s) t)
    (hq_x_pos : ContDiffAt ℝ 2 (fun y ↦ q y t) x)
    (hq_x_neg : ContDiffAt ℝ 2 (fun y ↦ q y t) (-x)) :
    deriv (fun s ↦ star (q (-x) s) * q x s) t =
      deriv (fun y ↦ (-I) * (star (deriv (fun z ↦ q z t) (-y)) * q y t +
        star (q (-y) t) * deriv (fun z ↦ q z t) y)) x +
      I * (q x t * star (Y (-x) t) - star (q (-x) t) * Y x t) := by
  have hp0 := differentiableAt_iteratedDeriv_x hq_x_pos (by decide : 0 < 2)
  have hp1 := differentiableAt_iteratedDeriv_x hq_x_pos (by decide : 1 < 2)
  have hn0 := differentiableAt_iteratedDeriv_x hq_x_neg (by decide : 0 < 2)
  have hn1 := differentiableAt_iteratedDeriv_x hq_x_neg (by decide : 1 < 2)
  rw [iteratedDeriv_zero] at hp0 hn0
  rw [iteratedDeriv_one] at hp1 hn1
  have hn0s : DifferentiableAt ℝ (fun y ↦ star (q (-y) t)) x := differentiableAt_star_neg hn0
  have hn1s : DifferentiableAt ℝ (fun y ↦ star (deriv (fun z ↦ q z t) (-y))) x :=
    differentiableAt_star_neg hn1
  have hts := differentiableAt_star (hq_t (-x))
  rw [deriv_fun_mul hts (hq_t x), deriv_star (hq_t (-x))]
  rw [deriv_const_mul_field (-I),
    deriv_fun_add (hn1s.fun_mul hp0) (hn0s.fun_mul hp1),
    deriv_fun_mul hn1s hp0, deriv_fun_mul hn0s hp1,
    deriv_star_neg_apply hn1, deriv_star_neg_apply hn0]
  have hres_pos := hres x
  have hres_neg := hres (-x)
  rw [quasiNonlocalNLSResidual_def, iteratedDeriv_succ, iteratedDeriv_one]
    at hres_pos hres_neg
  rw [neg_neg] at hres_neg
  have hI : I * (-I) = (1 : ℂ) := by
    calc
      I * (-I) = -(I ^ 2) := by ring
      _ = 1 := by rw [Complex.I_sq]; ring
  have hqt_pos : deriv (fun s ↦ q x s) t =
      (-I) * (deriv (deriv fun y ↦ q y t) x +
        (sigma : ℂ) * q x t * star (q (-x) t) * q x t + Y x t) := by
    have h1 : I * deriv (fun s ↦ q x s) t =
        deriv (deriv fun y ↦ q y t) x +
          (sigma : ℂ) * q x t * star (q (-x) t) * q x t + Y x t := by
      linear_combination hres_pos
    calc
      deriv (fun s ↦ q x s) t = (I * deriv (fun s ↦ q x s) t) * (-I) := by
        rw [mul_right_comm, hI, one_mul]
      _ = (-I) * (deriv (deriv fun y ↦ q y t) x +
            (sigma : ℂ) * q x t * star (q (-x) t) * q x t + Y x t) := by rw [h1]; ring
  have hqt_neg : deriv (fun s ↦ q (-x) s) t =
      (-I) * (deriv (deriv fun y ↦ q y t) (-x) +
        (sigma : ℂ) * q (-x) t * star (q x t) * q (-x) t + Y (-x) t) := by
    have h1 : I * deriv (fun s ↦ q (-x) s) t =
        deriv (deriv fun y ↦ q y t) (-x) +
          (sigma : ℂ) * q (-x) t * star (q x t) * q (-x) t + Y (-x) t := by
      linear_combination hres_neg
    calc
      deriv (fun s ↦ q (-x) s) t = (I * deriv (fun s ↦ q (-x) s) t) * (-I) := by
        rw [mul_right_comm, hI, one_mul]
      _ = (-I) * (deriv (deriv fun y ↦ q y t) (-x) +
            (sigma : ℂ) * q (-x) t * star (q x t) * q (-x) t + Y (-x) t) := by rw [h1]; ring
  rw [hqt_pos, hqt_neg]
  simp only [star_mul, star_add, star_neg, Complex.star_def, Complex.conj_I,
    Complex.conj_ofReal, starRingEnd_self_apply]
  ring

/-- Integrated spatial anomalous source term for the first quasi-nonlocal NLS charge on
$[-L, L]$ (`E75` line 1). -/
theorem integral_Icc_nonlocalNLSAnomaly1 (q Y : ℝ → ℝ → ℂ) (L t : ℝ)
    (hqY : IntervalIntegrable (fun x ↦ star (q (-x) t) * Y x t) volume (-L) L) :
    (∫ x in (-L)..L, I * (q x t * star (Y (-x) t) - star (q (-x) t) * Y x t)) =
      ∫ x in (-L)..L, ((2 * Complex.im (star (q x t) * Y (-x) t) : ℝ) : ℂ) := by
  have h1 : (∫ x in (-L)..L, q x t * star (Y (-x) t)) =
      ∫ x in (-L)..L, star (star (q (-x) t) * Y x t) := by
    have hcomp := intervalIntegral.integral_comp_neg
      (f := fun x ↦ q (-x) t * star (Y x t)) (a := -L) (b := L)
    have heq : (fun x ↦ q (-x) t * star (Y x t)) = fun x ↦ star (star (q (-x) t) * Y x t) := by
      ext x
      simp [star_mul, mul_comm]
    rw [← heq]
    simpa using hcomp
  have hqY_star : IntervalIntegrable (fun x ↦ star (star (q (-x) t) * Y x t)) volume (-L) L :=
    intervalIntegrable_star hqY
  have h_sub1 :
      (∫ x in (-L)..L, q x t * star (Y (-x) t) - star (q (-x) t) * Y x t) =
        (∫ x in (-L)..L, q x t * star (Y (-x) t)) -
          ∫ x in (-L)..L, star (q (-x) t) * Y x t := by
    have hqY_flip : IntervalIntegrable (fun x ↦ q x t * star (Y (-x) t)) volume (-L) L := by
      have h := intervalIntegrable_comp_neg hqY_star
      have heq : (fun x ↦ star (star (q (-(-x)) t) * Y (-x) t)) =
          fun x ↦ q x t * star (Y (-x) t) := by
        ext x
        simp [star_mul, mul_comm]
      simpa [heq] using h
    exact intervalIntegral.integral_sub hqY_flip hqY
  rw [intervalIntegral.integral_const_mul, h_sub1, h1,
    ← intervalIntegral.integral_sub hqY_star hqY,
    ← intervalIntegral.integral_const_mul]
  have hcomp2 := intervalIntegral.integral_comp_neg
    (f := fun x ↦ ((2 * Complex.im (star (q x t) * Y (-x) t) : ℝ) : ℂ)) (a := -L) (b := L)
  have heq2 : (fun x ↦ ((2 * Complex.im (star (q (-x) t) * Y x t) : ℝ) : ℂ)) =
      fun x ↦ I * (star (star (q (-x) t) * Y x t) - star (q (-x) t) * Y x t) := by
    ext x
    exact two_im_eq_I_mul_sub (star (q (-x) t) * Y x t)
  have hcomp2' :
      (∫ x in (-L)..L, ((2 * Complex.im (star (q (-x) t) * Y x t) : ℝ) : ℂ)) =
        ∫ x in (-L)..L, ((2 * Complex.im (star (q x t) * Y (-x) t) : ℝ) : ℂ) := by
    simpa using hcomp2
  rw [← hcomp2']
  exact intervalIntegral.integral_congr fun x _ ↦ (congrFun heq2 x).symm

/-- Integrated spatial anomalous source term for the second quasi-nonlocal NLS charge on
$[-L, L]$, showing the integrand is $4\,\mathrm{Im}(q_{d,x}^*(x, t) \mathcal{Y}(-x, t))$ (rather
than $\mathrm{Re}$ as printed in `E75` line 2). -/
theorem integral_Icc_nonlocalNLSAnomaly2 (q Y : ℝ → ℝ → ℂ) (L t : ℝ)
    (hqY : IntervalIntegrable (fun x ↦ deriv (fun y ↦ q y t) x * star (Y (-x) t)) volume (-L) L) :
    (∫ x in (-L)..L, 2 * I * (deriv (fun y ↦ q y t) x * star (Y (-x) t) -
        star (deriv (fun y ↦ q y t) (-x)) * Y x t)) =
      ∫ x in (-L)..L, ((4 * Complex.im (star (deriv (fun y ↦ q y t) x) * Y (-x) t) : ℝ) : ℂ) := by
  have h1 : (∫ x in (-L)..L, star (deriv (fun y ↦ q y t) (-x)) * Y x t) =
      ∫ x in (-L)..L, star (deriv (fun y ↦ q y t) x * star (Y (-x) t)) := by
    have hcomp := intervalIntegral.integral_comp_neg
      (f := fun x ↦ star (deriv (fun y ↦ q y t) x) * Y (-x) t) (a := -L) (b := L)
    have heq : (fun x ↦ star (deriv (fun y ↦ q y t) x) * Y (-x) t) =
        fun x ↦ star (deriv (fun y ↦ q y t) x * star (Y (-x) t)) := by
      ext x
      simp [star_mul, mul_comm]
    rw [← heq]
    simpa using hcomp
  have hqY_star : IntervalIntegrable
      (fun x ↦ star (deriv (fun y ↦ q y t) x * star (Y (-x) t))) volume (-L) L :=
    intervalIntegrable_star hqY
  have h_sub1 :
      (∫ x in (-L)..L, deriv (fun y ↦ q y t) x * star (Y (-x) t) -
          star (deriv (fun y ↦ q y t) (-x)) * Y x t) =
        (∫ x in (-L)..L, deriv (fun y ↦ q y t) x * star (Y (-x) t)) -
          ∫ x in (-L)..L, star (deriv (fun y ↦ q y t) (-x)) * Y x t := by
    have hqY_flip :
        IntervalIntegrable (fun x ↦ star (deriv (fun y ↦ q y t) (-x)) * Y x t) volume (-L) L := by
      have h := intervalIntegrable_comp_neg hqY_star
      have heq : (fun x ↦ star (deriv (fun y ↦ q y t) (-x) * star (Y (-(-x)) t))) =
          fun x ↦ star (deriv (fun y ↦ q y t) (-x)) * Y x t := by
        ext x
        simp [star_mul, mul_comm]
      simpa [heq] using h
    exact intervalIntegral.integral_sub hqY hqY_flip
  rw [intervalIntegral.integral_const_mul, h_sub1, h1,
    ← intervalIntegral.integral_sub hqY hqY_star,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  have h := two_im_eq_I_mul_sub (star (deriv (fun y ↦ q y t) x) * Y (-x) t)
  simp only [star_mul, star_star] at h
  calc
    2 * I * (deriv (fun y ↦ q y t) x * star (Y (-x) t) -
        star (deriv (fun y ↦ q y t) x * star (Y (-x) t)))
      = 2 * (I * (star (Y (-x) t) * deriv (fun y ↦ q y t) x -
          star (deriv (fun y ↦ q y t) x) * Y (-x) t)) := by
          simp only [star_mul, star_star]
          ring
    _ = 2 * ((2 * (star (deriv (fun y ↦ q y t) x) * Y (-x) t).im : ℝ) : ℂ) := by rw [← h]
    _ = ((4 * (star (deriv (fun y ↦ q y t) x) * Y (-x) t).im : ℝ) : ℂ) := by
          push_cast
          ring

/-- Local density time-derivative identity for the corrected third quasi-nonlocal NLS density
$q_{d,x}(x,t) q_{d,x}^*(-x,t) + \frac{\sigma}{2} q_d^2(x,t) q_d^{*2}(-x,t)$ (`E74`–`E75` line 3
repair). -/
theorem deriv_t_nonlocalNLSCharge3_true_density {sigma : ℝ} {q Y : ℝ → ℝ → ℂ} {x t : ℝ}
    (hres : ∀ y : ℝ, quasiNonlocalNLSResidual sigma q Y y t = 0)
    (hq : ContDiff ℝ 3 (fun p : ℝ × ℝ ↦ q p.1 p.2)) :
    deriv (fun s ↦ deriv (fun y ↦ q y s) x * star (deriv (fun y ↦ q y s) (-x)) +
        ((sigma : ℂ) / 2) * q x s ^ 2 * star (q (-x) s) ^ 2) t =
      deriv (fun y ↦ deriv (fun s ↦ q y s) t * star (deriv (fun z ↦ q z t) (-y)) -
        deriv (fun z ↦ q z t) y * star (deriv (fun s ↦ q (-y) s) t)) x -
      (deriv (fun s ↦ q x s) t * star (Y (-x) t) +
        star (deriv (fun s ↦ q (-x) s) t) * Y x t) := by
  have hq2 : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ q p.1 p.2) := hq.of_le (by decide)
  have hq_t_pos := differentiableAt_eval_t hq (by decide) x t
  have hq_t_neg := differentiableAt_eval_t hq (by decide) (-x) t
  have hq_ts_neg := differentiableAt_star hq_t_neg
  have hqx_cont := contDiff_partial_x (n := 2) hq
  have hqx_t_pos := differentiableAt_eval_t (w := fun y s ↦ deriv (fun z ↦ q z s) y)
    hqx_cont (by decide) x t
  have hqx_t_neg := differentiableAt_eval_t (w := fun y s ↦ deriv (fun z ↦ q z s) y)
    hqx_cont (by decide) (-x) t
  have hqx_ts_neg := differentiableAt_star hqx_t_neg
  have hq_x_pos : ContDiffAt ℝ 3 (fun y ↦ q y t) x :=
    (hq.comp (contDiff_id.prodMk contDiff_const)).contDiffAt
  have hq_x_neg : ContDiffAt ℝ 3 (fun y ↦ q y t) (-x) :=
    (hq.comp (contDiff_id.prodMk contDiff_const)).contDiffAt
  have hp1 := differentiableAt_iteratedDeriv_x hq_x_pos (by decide : 1 < 3)
  have hn1 := differentiableAt_iteratedDeriv_x hq_x_neg (by decide : 1 < 3)
  rw [iteratedDeriv_one] at hp1 hn1
  have hn1s : DifferentiableAt ℝ (fun y ↦ star (deriv (fun z ↦ q z t) (-y))) x :=
    differentiableAt_star_neg hn1
  have hqt_cont := contDiff_partial_t (n := 2) hq
  have hqt_x_pos := differentiableAt_eval_x (w := fun y s ↦ deriv (fun r ↦ q y r) s)
    hqt_cont (by decide) x t
  have hqt_x_neg := differentiableAt_eval_x (w := fun y s ↦ deriv (fun r ↦ q y r) s)
    hqt_cont (by decide) (-x) t
  have hqts_x_neg : DifferentiableAt ℝ (fun y ↦ star (deriv (fun s ↦ q (-y) s) t)) x :=
    differentiableAt_star_neg hqt_x_neg
  have hq_t_pos2 : DifferentiableAt ℝ (fun s ↦ q x s ^ 2) t := hq_t_pos.pow 2
  have hq_ts_neg2 : DifferentiableAt ℝ (fun s ↦ star (q (-x) s) ^ 2) t := hq_ts_neg.pow 2
  have hq_t_pos2c : DifferentiableAt ℝ (fun s ↦ ((sigma : ℂ) / 2) * q x s ^ 2) t :=
    hq_t_pos2.const_mul ((sigma : ℂ) / 2)
  rw [deriv_fun_add (hqx_t_pos.fun_mul hqx_ts_neg) (hq_t_pos2c.fun_mul hq_ts_neg2),
    deriv_fun_mul hqx_t_pos hqx_ts_neg,
    deriv_fun_mul hq_t_pos2c hq_ts_neg2,
    deriv_const_mul_field ((sigma : ℂ) / 2), deriv_fun_pow hq_t_pos 2,
    deriv_fun_pow hq_ts_neg 2, deriv_star hqx_t_neg, deriv_star hq_t_neg,
    deriv_t_deriv_x_eq hq2 x t, deriv_t_deriv_x_eq hq2 (-x) t]
  rw [deriv_fun_sub (hqt_x_pos.fun_mul hn1s) (hp1.fun_mul hqts_x_neg),
    deriv_fun_mul hqt_x_pos hn1s, deriv_fun_mul hp1 hqts_x_neg,
    deriv_star_neg_apply hn1, deriv_star_neg_apply hqt_x_neg]
  have hres_pos := hres x
  have hres_neg := hres (-x)
  rw [quasiNonlocalNLSResidual_def, iteratedDeriv_succ, iteratedDeriv_one]
    at hres_pos hres_neg
  rw [neg_neg] at hres_neg
  have hres_neg_conj : -I * star (deriv (fun s ↦ q (-x) s) t) -
      star (deriv (deriv fun y ↦ q y t) (-x)) -
      (sigma : ℂ) * star (q (-x) t) * q x t * star (q (-x) t) - star (Y (-x) t) = 0 := by
    have hc := congrArg star hres_neg
    simp only [star_sub, star_mul, Complex.star_def, Complex.conj_I, Complex.conj_ofReal,
      starRingEnd_self_apply, star_zero] at hc
    simpa [mul_comm] using hc
  simp only [Complex.star_def] at hres_neg_conj ⊢
  norm_num
  have hsq : (starRingEnd ℂ) (q (-x) t) = star (q (-x) t) := rfl
  rw [hsq] at hres_neg_conj ⊢
  linear_combination -deriv (fun s ↦ q x s) t * hres_neg_conj -
    (starRingEnd ℂ) (deriv (fun s ↦ q (-x) s) t) * hres_pos

/-- Counterexample demonstrating the discrepancies in `E74` line 3 and `E75` lines 2–3:
for $q(x, t) = e^{x - t}$, $\sigma = 1$, and $\mathcal{Y}(x, t) = (-i - 1)e^{x - t} - e^{x - 3t}$,
the quasi-nonlocal NLS residual vanishes identically, yet:
1. $\partial_t \rho_2(0, 0) = -4$ whereas `E75` line 2 predicts
   $4\,\mathrm{Re}(q_x^*(0, 0)\mathcal{Y}(0, 0)) = -8 \neq -4$;
2. $\partial_t (q_x(x, t)q_x^*(-x, t) - q(x, t)^2 q^*(-x, t)^2)(0, 0) = 2$ whereas `E75` line 3
   predicts $2\,\mathrm{Re}(q_t^*(0, 0)\mathcal{Y}^*(0, 0)) = 4 \neq 2$. -/
theorem e74_e75_nonlocalNLS_errata_counterexample :
    ∃ q Y : ℝ → ℝ → ℂ,
      (∀ x t : ℝ, quasiNonlocalNLSResidual 1 q Y x t = 0) ∧
      deriv (fun s ↦ deriv (fun y ↦ q y s) 0 * star (q 0 s) +
        q 0 s * star (deriv (fun y ↦ q y s) 0)) 0 ≠
        4 * ((Complex.re (star (deriv (fun y ↦ q y 0) 0) * Y 0 0) : ℝ) : ℂ) ∧
      deriv (fun s ↦ deriv (fun y ↦ q y s) 0 * star (deriv (fun y ↦ q y s) 0) -
        q 0 s ^ 2 * star (q 0 s) ^ 2) 0 ≠
        2 * ((Complex.re (star (deriv (fun s ↦ q 0 s) 0) * star (Y 0 0)) : ℝ) : ℂ) := by
  let q : ℝ → ℝ → ℂ := fun x t ↦ Complex.exp ((x - t : ℝ) : ℂ)
  let Y : ℝ → ℝ → ℂ := fun x t ↦
    (-I - 1) * Complex.exp ((x - t : ℝ) : ℂ) - Complex.exp ((x - 3 * t : ℝ) : ℂ)
  have hqt : ∀ x t : ℝ, deriv (fun s ↦ q x s) t = -Complex.exp ((x - t : ℝ) : ℂ) := by
    intro x t
    have h1 : HasDerivAt (fun s : ℝ ↦ ((x - s : ℝ) : ℂ)) (-1 : ℂ) t := by
      simpa using (((hasDerivAt_const t x).sub (hasDerivAt_id t)).ofReal_comp)
    have h2 := (Complex.hasDerivAt_exp ((x - t : ℝ) : ℂ)).scomp t h1
    have h2d : deriv (fun s ↦ q x s) t = (-1 : ℂ) • Complex.exp ((x - t : ℝ) : ℂ) := by
      simpa [q, Function.comp_def] using h2.deriv
    rw [h2d]
    simp
  have hqx : ∀ x t : ℝ, deriv (fun y ↦ q y t) x = Complex.exp ((x - t : ℝ) : ℂ) := by
    intro x t
    have h1 : HasDerivAt (fun y : ℝ ↦ ((y - t : ℝ) : ℂ)) (1 : ℂ) x := by
      simpa using (((hasDerivAt_id x).sub (hasDerivAt_const x t)).ofReal_comp)
    have h2 := (Complex.hasDerivAt_exp ((x - t : ℝ) : ℂ)).scomp x h1
    have h2d : deriv (fun y ↦ q y t) x = (1 : ℂ) • Complex.exp ((x - t : ℝ) : ℂ) := by
      simpa [q, Function.comp_def] using h2.deriv
    rw [h2d]
    simp
  have hqxx : ∀ x t : ℝ, iteratedDeriv 2 (fun y ↦ q y t) x = Complex.exp ((x - t : ℝ) : ℂ) := by
    intro x t
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hfun : deriv (fun y ↦ q y t) = fun y ↦ q y t := funext fun y ↦ hqx y t
    rw [hfun, hqx x t]
  refine ⟨q, Y, ?_, ?_, ?_⟩
  · intro x t
    rw [quasiNonlocalNLSResidual_def, hqt x t, hqxx x t]
    have hstar : star (q (-x) t) = Complex.exp ((-x - t : ℝ) : ℂ) := by
      simp only [q, Complex.star_def, ← Complex.exp_conj, Complex.conj_ofReal]
    rw [hstar]
    dsimp only [q, Y]
    have hexp : Complex.exp ((x - t : ℝ) : ℂ) * Complex.exp ((-x - t : ℝ) : ℂ) *
        Complex.exp ((x - t : ℝ) : ℂ) = Complex.exp ((x - 3 * t : ℝ) : ℂ) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    push_cast at hexp ⊢
    linear_combination -hexp
  · have hrho2 : (fun s ↦ deriv (fun y ↦ q y s) 0 * star (q 0 s) +
        q 0 s * star (deriv (fun y ↦ q y s) 0)) = fun s ↦ 2 * Complex.exp ((-2 * s : ℝ) : ℂ) := by
      ext s
      rw [hqx 0 s]
      have hstar : star (Complex.exp ((0 - s : ℝ) : ℂ)) = Complex.exp ((0 - s : ℝ) : ℂ) := by
        simp only [Complex.star_def, ← Complex.exp_conj, Complex.conj_ofReal]
      dsimp only [q]
      rw [hstar, ← Complex.exp_add]
      have harg : ((0 - s : ℝ) : ℂ) + ((0 - s : ℝ) : ℂ) = ((-2 * s : ℝ) : ℂ) := by
        push_cast
        ring
      rw [harg]
      ring
    have hd2 : deriv (fun s ↦ 2 * Complex.exp ((-2 * s : ℝ) : ℂ)) 0 = -4 := by
      have h1 : HasDerivAt (fun s : ℝ ↦ ((-2 * s : ℝ) : ℂ)) (-2 : ℂ) 0 := by
        simpa using (((hasDerivAt_id (0 : ℝ)).const_mul (-2 : ℝ)).ofReal_comp)
      have h2 := ((Complex.hasDerivAt_exp _).scomp (0 : ℝ) h1).const_mul (2 : ℂ)
      have h2d : deriv (fun s ↦ 2 * Complex.exp ((-2 * s : ℝ) : ℂ)) 0 =
          2 * ((-2 : ℂ) • Complex.exp ((-2 * 0 : ℝ) : ℂ)) := by
        simpa [Function.comp_def] using h2.deriv
      rw [h2d]
      norm_num
    rw [hrho2, hd2, hqx 0 0]
    simp only [Y, sub_zero, mul_zero, Complex.ofReal_zero, Complex.exp_zero, star_one, one_mul,
      mul_one]
    have hre : ((-I - 1 : ℂ) - 1).re = -2 := by simp; norm_num
    rw [hre]
    norm_num
  · have hrho3 : (fun s ↦ deriv (fun y ↦ q y s) 0 * star (deriv (fun y ↦ q y s) 0) -
        q 0 s ^ 2 * star (q 0 s) ^ 2) =
        fun s ↦ Complex.exp ((-2 * s : ℝ) : ℂ) - Complex.exp ((-4 * s : ℝ) : ℂ) := by
      ext s
      rw [hqx 0 s]
      have hstar : star (Complex.exp ((0 - s : ℝ) : ℂ)) = Complex.exp ((0 - s : ℝ) : ℂ) := by
        simp only [Complex.star_def, ← Complex.exp_conj, Complex.conj_ofReal]
      dsimp only [q]
      rw [hstar]
      have harg2 : ((0 - s : ℝ) : ℂ) + ((0 - s : ℝ) : ℂ) = ((-2 * s : ℝ) : ℂ) := by
        push_cast
        ring
      have harg4 : ((-2 * s : ℝ) : ℂ) + ((-2 * s : ℝ) : ℂ) = ((-4 * s : ℝ) : ℂ) := by
        push_cast
        ring
      rw [sq, ← Complex.exp_add, harg2, ← Complex.exp_add, harg4]
    have hd3 : deriv (fun s ↦ Complex.exp ((-2 * s : ℝ) : ℂ) -
        Complex.exp ((-4 * s : ℝ) : ℂ)) 0 = 2 := by
      have h1 : HasDerivAt (fun s : ℝ ↦ ((-2 * s : ℝ) : ℂ)) (-2 : ℂ) 0 := by
        simpa using (((hasDerivAt_id (0 : ℝ)).const_mul (-2 : ℝ)).ofReal_comp)
      have h2 : HasDerivAt (fun s : ℝ ↦ ((-4 * s : ℝ) : ℂ)) (-4 : ℂ) 0 := by
        simpa using (((hasDerivAt_id (0 : ℝ)).const_mul (-4 : ℝ)).ofReal_comp)
      have he1 : HasDerivAt (fun s : ℝ ↦ Complex.exp ((-2 * s : ℝ) : ℂ))
          ((-2 : ℂ) • Complex.exp ((-2 * 0 : ℝ) : ℂ)) 0 := by
        simpa [Function.comp_def] using (Complex.hasDerivAt_exp _).scomp (0 : ℝ) h1
      have he2 : HasDerivAt (fun s : ℝ ↦ Complex.exp ((-4 * s : ℝ) : ℂ))
          ((-4 : ℂ) • Complex.exp ((-4 * 0 : ℝ) : ℂ)) 0 := by
        simpa [Function.comp_def] using (Complex.hasDerivAt_exp _).scomp (0 : ℝ) h2
      rw [deriv_fun_sub he1.differentiableAt he2.differentiableAt, he1.deriv, he2.deriv]
      norm_num
    rw [hrho3, hd3, hqt 0 0]
    simp only [Y, sub_zero, mul_zero, Complex.ofReal_zero, Complex.exp_zero, star_neg, star_one,
      mul_one]
    have hre : ((-1 : ℂ) * star ((-I - 1 : ℂ) - 1)).re = 2 := by simp; norm_num
    rw [hre]
    norm_num

/-! ### Nonlocal NLS 1-soliton (`NEq4`) and nonlocal AB-KdV multi-soliton (`NEq5`) -/

/-- The nonlocal NLS 1-soliton (`NEq4`) is not $\mathcal{PT}$-even in general. -/
theorem nonlocalNLSOneSoliton_not_ptEven :
    ¬IsPTEvenScalar (nonlocalNLSOneSoliton 1 0 0 0) := by
  intro hpt
  have h := hpt 1 0
  simp only [ptScalar_apply, nonlocalNLSOneSoliton_def] at h
  norm_num at h
  have hstar : (starRingEnd ℂ) (Complex.exp (2 : ℂ)) = Complex.exp (2 : ℂ) := by
    have heq : (2 : ℂ) = ((2 : ℝ) : ℂ) := by norm_num
    rw [heq, ← Complex.exp_conj, Complex.conj_ofReal]
  rw [hstar] at h
  have hre := congrArg Complex.re h
  have he2 : Complex.exp (2 : ℂ) = ((Real.exp 2 : ℝ) : ℂ) := by
    have hc : (2 : ℂ) = ((2 : ℝ) : ℂ) := by norm_num
    rw [hc, ← Complex.ofReal_exp]
  have hem2 : Complex.exp (-2 : ℂ) = ((Real.exp (-2) : ℝ) : ℂ) := by
    have hc : (-2 : ℂ) = ((-2 : ℝ) : ℂ) := by norm_num
    rw [hc, ← Complex.ofReal_exp]
  rw [he2, hem2] at hre
  simp only [Complex.ofReal_re] at hre
  have hlt : Real.exp (-2) < Real.exp 2 := Real.exp_lt_exp.mpr (by norm_num)
  linarith

/-- The nonlocal NLS 1-soliton (`NEq4`) is not $\mathcal{PT}$-odd in general either, confirming
that it possesses no definite $\mathcal{PT}$-behavior. -/
theorem nonlocalNLSOneSoliton_not_ptOdd :
    ¬IsPTOddScalar (nonlocalNLSOneSoliton 1 0 0 0) := by
  intro hpt
  have h := hpt 1 0
  simp only [ptScalar_apply, nonlocalNLSOneSoliton_def] at h
  norm_num at h
  have hstar : (starRingEnd ℂ) (Complex.exp (2 : ℂ)) = Complex.exp (2 : ℂ) := by
    have heq : (2 : ℂ) = ((2 : ℝ) : ℂ) := by norm_num
    rw [heq, ← Complex.exp_conj, Complex.conj_ofReal]
  rw [hstar] at h
  have hre := congrArg Complex.re h
  simp only [Complex.neg_re, Complex.mul_re, Complex.inv_re, Complex.add_re, Complex.one_re] at hre
  have hexp2 : (Complex.exp (2 : ℂ)).re = Real.exp 2 := by
    have hc : (2 : ℂ) = ((2 : ℝ) : ℂ) := by norm_num
    rw [hc, ← Complex.exp_ofReal_re]
  have hexpm2 : (Complex.exp (-2 : ℂ)).re = Real.exp (-2) := by
    have hc : (-2 : ℂ) = ((-2 : ℝ) : ℂ) := by norm_num
    rw [hc, ← Complex.exp_ofReal_re]
  rw [hexp2, hexpm2] at hre
  norm_num at hre
  have hpos1 : 0 < 1 + Real.exp 2 := by linarith [Real.exp_pos 2]
  have hpos2 : 0 < 1 + Real.exp (-2) := by linarith [Real.exp_pos (-2)]
  have hnsq1 : 0 ≤ Complex.normSq (1 + Complex.exp (2 : ℂ)) := Complex.normSq_nonneg _
  have hnsq2 : 0 < Complex.normSq (1 + Complex.exp (-2 : ℂ)) := by
    refine Complex.normSq_pos.mpr fun h0 ↦ ?_
    have h0re := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.one_re, hexpm2, Complex.zero_re] at h0re
    linarith
  have hdiv1 : 0 ≤ (1 + Real.exp 2) / Complex.normSq (1 + Complex.exp (2 : ℂ)) :=
    div_nonneg hpos1.le hnsq1
  have hdiv2 : 0 < (1 + Real.exp (-2)) / Complex.normSq (1 + Complex.exp (-2 : ℂ)) :=
    div_pos hpos2 hnsq2
  linarith

/-- The nonlocal AB-KdV multi-soliton profile (`NEq5`) is $\mathcal{PT}$-even for all weights $K$
and wave-numbers $k$. -/
theorem isPTEvenReal_nonlocalABKdVMultiSoliton {N : ℕ} (K : (Fin N → Bool) → ℝ)
    (k : Fin N → ℝ) :
    IsPTEvenReal (nonlocalABKdVMultiSoliton K k) := by
  let phi : ℝ → ℝ → ℝ := fun y s ↦
    Real.log (∑ nu : Fin N → Bool, K nu * Real.cosh ((1 / 2 : ℝ) * ∑ j : Fin N,
      (if nu j then (1 : ℝ) else -1) * (k j * y - k j ^ 3 * s)))
  have hphi_even : ∀ y s : ℝ, phi (-y) (-s) = phi y s := by
    intro y s
    dsimp only [phi]
    congr 1
    refine Finset.sum_congr rfl fun nu _ ↦ ?_
    have harg :
        (1 / 2 : ℝ) * ∑ j : Fin N,
          (if nu j then (1 : ℝ) else -1) * (k j * -y - k j ^ 3 * -s) =
        -((1 / 2 : ℝ) * ∑ j : Fin N,
          (if nu j then (1 : ℝ) else -1) * (k j * y - k j ^ 3 * s)) := by
      rw [← mul_neg, ← Finset.sum_neg_distrib]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [harg, Real.cosh_neg]
  intro x t
  simp only [ptReal_apply, nonlocalABKdVMultiSoliton_def]
  have hfun : (fun y ↦ phi y (-t)) = fun y ↦ phi (-y) t := by
    ext y
    simpa using (hphi_even y (-t)).symm
  have hcomp_eq : iteratedDeriv 2 (fun y ↦ phi (-y) t) (-x) =
      iteratedDeriv 2 (fun y ↦ phi y t) x := by
    simpa [smul_eq_mul] using (iteratedDeriv_comp_neg 2 (fun y ↦ phi y t) (-x))
  change 2 * iteratedDeriv 2 (fun y ↦ phi y (-t)) (-x) = 2 * iteratedDeriv 2 (fun y ↦ phi y t) x
  rw [hfun, hcomp_eq]

end

end Papers.arxiv_2510_05065
