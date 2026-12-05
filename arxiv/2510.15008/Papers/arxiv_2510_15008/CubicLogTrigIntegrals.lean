module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge Antonio González Layja, "Evaluating
   Six Apéry-like Series of Weight $5$", arXiv:2510.15008, https://arxiv.org/abs/2510.15008,
   DOI: https://doi.org/10.1080/10652469.2025.2507205. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_15008.Defs

import PaperLib.Analysis.SpecialFunctions.ComplexDilogarithm
import PaperLib.Analysis.SpecialFunctions.LogSine
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Cubic Logarithmic-Trigonometric Integrals

This module formalizes Lemma 5 and Equation `(2.1)` of Jorge
Antonio González Layja, *Evaluating Six Apéry-like Series of Weight $5$*, `arXiv:2510.15008v1`,
under standard Lean axioms on canonical shared carriers (`Real.log`, `Real.sin`, `Real.cos`,
`Real.tan`, `ProbabilityTheory.beta`, `Real.polygamma`, `TauCeti.Polylog.polylog`, and
`riemannZeta`).

## Main declarations

- `Papers.arxiv_2510_15008.intervalIntegrable_log_sin_cube`,
  `Papers.arxiv_2510_15008.intervalIntegrable_log_sin_mul_log_cos_sq`,
  `Papers.arxiv_2510_15008.intervalIntegrable_mul_log_tan_cube`: integrability on
  $[0, \pi / 2]$ of $\ln^3(\sin x)$, $\ln(\sin x)\ln^2(\cos x)$, and $x\ln^3(\tan x)$.
- `Papers.arxiv_2510_15008.lemma5_i`, `Papers.arxiv_2510_15008.lemma5_ii`: closed-form
  evaluations of $\int_0^{\pi/2} \ln^3(\sin x)\,dx$ and
  $\int_0^{\pi/2} \ln(\sin x)\ln^2(\cos x)\,dx$ via parametric third derivatives of the
  trigonometric Euler beta integral and polygamma values at $1$ and $1/2$.
- `Papers.arxiv_2510_15008.eq_2_1`, `Papers.arxiv_2510_15008.lemma5_iii`: double-integral
  representation and closed-form evaluation of
  $\int_0^{\pi/2} x\ln^3(\tan x)\,dx$ in terms of $\zeta(5)$ and $\zeta(2)\zeta(3)$ via the
  trilogarithm inversion relation $\mathrm{Li}_3(-t) - \mathrm{Li}_3(-1/t)$ and odd harmonic sums.

## Source correspondence

- `main.tex` (`arXiv:2510.15008v1`), Section 2:
  - Lemma 5 `(i)` (`\label{lma5}`, `main.tex:173,178-184`): `intervalIntegrable_log_sin_cube`,
    `lemma5_i`
  - Lemma 5 `(ii)` (`\label{lma5}`, `main.tex:174,186-188`):
    `intervalIntegrable_log_sin_mul_log_cos_sq`, `lemma5_ii`
  - Equation `(2.1)` (`\label{2.x20}`, `main.tex:190-196`): `eq_2_1`
  - Lemma 5 `(iii)` (`\label{lma5}`, `main.tex:175,190-213`):
    `intervalIntegrable_mul_log_tan_cube`, `lemma5_iii`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_15008

open Filter MeasureTheory Set
open scoped Topology

/-! ### Integrability and Parametric Differentiation of Beta-Log Integrals -/

private lemma abs_log_pow_le_rpow_neg_eighth {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) (r : ℕ) :
    |Real.log u| ^ r ≤ (8 * ((r : ℝ) + 1)) ^ r * u ^ (-(1 / 8 : ℝ)) := by
  set c : ℝ := 8 * ((r : ℝ) + 1)
  have hc : 0 < c := by dsimp [c]; positivity
  have hlog_nonpos : Real.log u ≤ 0 := Real.log_nonpos hu0.le hu1
  have hexp_le : -Real.log u ≤ c * u ^ (-(1 / c)) := by
    have h1 := (div_le_iff₀ hc).mp
      (by linarith [Real.add_one_le_exp ((-Real.log u) / c)] :
        (-Real.log u) / c ≤ Real.exp ((-Real.log u) / c))
    rw [show Real.exp ((-Real.log u) / c) = u ^ (-(1 / c)) by
      rw [Real.rpow_def_of_pos hu0]; congr 1; ring] at h1
    linarith
  have hpow : |Real.log u| ^ r ≤ c ^ r * u ^ (-(r : ℝ) / c) := by
    rw [abs_of_nonpos hlog_nonpos]
    calc (-Real.log u) ^ r ≤ (c * u ^ (-(1 / c))) ^ r :=
          pow_le_pow_left₀ (by linarith) hexp_le r
      _ = c ^ r * u ^ (-(r : ℝ) / c) := by
          rw [mul_pow, ← Real.rpow_natCast (u ^ _), ← Real.rpow_mul hu0.le]; congr 2; ring
  have hexp_cmp : -(1 / 8 : ℝ) ≤ -(r : ℝ) / c := by
    rw [neg_div, neg_le_neg_iff, div_le_div_iff₀ hc (by norm_num)]; dsimp [c]; linarith
  exact hpow.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge hu0 hu1 hexp_cmp) (by positivity))

private lemma integrableOn_sin_cos_neg_five_eighths :
    IntegrableOn (fun x : ℝ ↦ (Real.sin x) ^ (-(5 / 8 : ℝ)) * (Real.cos x) ^ (-(5 / 8 : ℝ)))
      (Ioo (0 : ℝ) (Real.pi / 2)) := by
  have hbase := (Real.intervalIntegrable_abs_two_mul_sin_half_rpow
    (by norm_num : (-1 : ℝ) < -(5 / 8 : ℝ)) 0 (2 * Real.pi)).comp_mul_left (c := 4)
  rw [show (0 : ℝ) / 4 = 0 by norm_num, show 2 * Real.pi / 4 = Real.pi / 2 by ring,
    intervalIntegrable_iff_integrableOn_Ioo_of_le (by positivity)] at hbase
  refine IntegrableOn.congr_fun (hbase.const_mul ((4 : ℝ) ^ (5 / 8 : ℝ)))
    (fun x hx ↦ ?_) measurableSet_Ioo
  have hs : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2, Real.pi_pos])
  have hc : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1, Real.pi_pos], hx.2⟩
  rw [show 4 * x / 2 = 2 * x by ring,
    show 2 * Real.sin (2 * x) = 4 * (Real.sin x * Real.cos x) by rw [Real.sin_two_mul]; ring,
    abs_of_pos (by positivity), Real.mul_rpow (by norm_num) (by positivity),
    Real.mul_rpow hs.le hc.le, ← mul_assoc, ← Real.rpow_add (by norm_num)]
  norm_num

private lemma sin_cos_rpow_log_bound (k m : ℕ) {α β x : ℝ} (hα : 1 / 4 < α) (hβ : 1 / 4 < β)
    (hx : x ∈ Ioo (0 : ℝ) (Real.pi / 2)) :
    ‖(Real.sin x) ^ (2 * α - 1) * (Real.cos x) ^ (2 * β - 1) *
        (Real.log (Real.sin x)) ^ k * (Real.log (Real.cos x)) ^ m‖ ≤
      ((8 * ((k : ℝ) + 1)) ^ k * (8 * ((m : ℝ) + 1)) ^ m) *
        ((Real.sin x) ^ (-(5 / 8 : ℝ)) * (Real.cos x) ^ (-(5 / 8 : ℝ))) := by
  have hs : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2, Real.pi_pos])
  have hc : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1, Real.pi_pos], hx.2⟩
  have hr1 := Real.rpow_le_rpow_of_exponent_ge hs (Real.sin_le_one x)
    (by linarith : -(1 / 2 : ℝ) ≤ 2 * α - 1)
  have hr2 := Real.rpow_le_rpow_of_exponent_ge hc (Real.cos_le_one x)
    (by linarith : -(1 / 2 : ℝ) ≤ 2 * β - 1)
  have hl1 := abs_log_pow_le_rpow_neg_eighth hs (Real.sin_le_one x) k
  have hl2 := abs_log_pow_le_rpow_neg_eighth hc (Real.cos_le_one x) m
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_pow, abs_pow,
    abs_of_pos (Real.rpow_pos_of_pos hs _), abs_of_pos (Real.rpow_pos_of_pos hc _)]
  calc (Real.sin x) ^ (2 * α - 1) * (Real.cos x) ^ (2 * β - 1) *
          |Real.log (Real.sin x)| ^ k * |Real.log (Real.cos x)| ^ m
      ≤ (Real.sin x) ^ (-(1 / 2 : ℝ)) * (Real.cos x) ^ (-(1 / 2 : ℝ)) *
          ((8 * ((k : ℝ) + 1)) ^ k * (Real.sin x) ^ (-(1 / 8 : ℝ))) *
          ((8 * ((m : ℝ) + 1)) ^ m * (Real.cos x) ^ (-(1 / 8 : ℝ))) := by gcongr
    _ = ((8 * ((k : ℝ) + 1)) ^ k * (8 * ((m : ℝ) + 1)) ^ m) *
          (((Real.sin x) ^ (-(1 / 2 : ℝ)) * (Real.sin x) ^ (-(1 / 8 : ℝ))) *
            ((Real.cos x) ^ (-(1 / 2 : ℝ)) * (Real.cos x) ^ (-(1 / 8 : ℝ)))) := by ring
    _ = _ := by rw [← Real.rpow_add hs, ← Real.rpow_add hc]; norm_num

private lemma integrableOn_sin_cos_rpow_log (k m : ℕ) {α β : ℝ} (hα : 1 / 4 < α)
    (hβ : 1 / 4 < β) :
    IntegrableOn
      (fun x : ℝ ↦ (Real.sin x) ^ (2 * α - 1) * (Real.cos x) ^ (2 * β - 1) *
        (Real.log (Real.sin x)) ^ k * (Real.log (Real.cos x)) ^ m)
      (Ioo (0 : ℝ) (Real.pi / 2)) := by
  refine (integrableOn_sin_cos_neg_five_eighths.const_mul
    ((8 * ((k : ℝ) + 1)) ^ k * (8 * ((m : ℝ) + 1)) ^ m)).mono'
    (by fun_prop : Measurable _).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  exact sin_cos_rpow_log_bound k m hα hβ hx

private lemma intervalIntegrable_log_sin_cos_pow (k m : ℕ) :
    IntervalIntegrable (fun x : ℝ ↦ (Real.log (Real.sin x)) ^ k * (Real.log (Real.cos x)) ^ m)
      volume (0 : ℝ) (Real.pi / 2) := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by positivity)]
  exact IntegrableOn.congr_fun
    (integrableOn_sin_cos_rpow_log k m (α := 1 / 2) (β := 1 / 2) (by norm_num) (by norm_num))
    (fun _ _ ↦ by norm_num) measurableSet_Ioo

/-- Integrability of $\ln^3(\sin x)$ on $[0, \pi / 2]$. -/
theorem intervalIntegrable_log_sin_cube :
    IntervalIntegrable (fun x : ℝ ↦ (Real.log (Real.sin x)) ^ 3)
      volume (0 : ℝ) (Real.pi / 2) := by
  simpa using intervalIntegrable_log_sin_cos_pow 3 0

/-- Integrability of $\ln(\sin x)\ln^2(\cos x)$ on $[0, \pi / 2]$. -/
theorem intervalIntegrable_log_sin_mul_log_cos_sq :
    IntervalIntegrable (fun x : ℝ ↦ Real.log (Real.sin x) * (Real.log (Real.cos x)) ^ 2)
      volume (0 : ℝ) (Real.pi / 2) := by
  simpa using intervalIntegrable_log_sin_cos_pow 1 2

/-- Integrability of $x \ln^3(\tan x)$ on $[0, \pi / 2]$. -/
theorem intervalIntegrable_mul_log_tan_cube :
    IntervalIntegrable (fun x : ℝ ↦ x * (Real.log (Real.tan x)) ^ 3)
      volume (0 : ℝ) (Real.pi / 2) := by
  have hcomb : IntervalIntegrable
      (fun x : ℝ ↦ (Real.log (Real.sin x)) ^ 3 -
        3 * ((Real.log (Real.sin x)) ^ 2 * (Real.log (Real.cos x)) ^ 1) +
        3 * ((Real.log (Real.sin x)) ^ 1 * (Real.log (Real.cos x)) ^ 2) -
        (Real.log (Real.cos x)) ^ 3) volume (0 : ℝ) (Real.pi / 2) :=
    ((((intervalIntegrable_log_sin_cos_pow 3 0).congr fun _ ↦ by simp).sub
      ((intervalIntegrable_log_sin_cos_pow 2 1).const_mul 3)).add
      ((intervalIntegrable_log_sin_cos_pow 1 2).const_mul 3)).sub
      ((intervalIntegrable_log_sin_cos_pow 0 3).congr fun _ ↦ by simp)
  refine (hcomb.congr_uIoo fun x hx ↦ ?_).continuousOn_mul continuousOn_id
  rw [uIoo_of_lt (by positivity)] at hx
  have hs : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2, Real.pi_pos])
  have hc : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1, Real.pi_pos], hx.2⟩
  rw [Real.tan_eq_sin_div_cos, Real.log_div hs.ne' hc.ne']; ring

private noncomputable def betaLogIntegral (k m : ℕ) (α β : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..(Real.pi / 2),
    (Real.sin x) ^ (2 * α - 1) * (Real.cos x) ^ (2 * β - 1) *
      (Real.log (Real.sin x)) ^ k * (Real.log (Real.cos x)) ^ m

private lemma betaLogIntegral_symm (k m : ℕ) (α β : ℝ) :
    betaLogIntegral k m α β = betaLogIntegral m k β α := by
  dsimp [betaLogIntegral]
  have h := intervalIntegral.integral_comp_sub_left
    (fun x : ℝ ↦ (Real.sin x) ^ (2 * α - 1) * (Real.cos x) ^ (2 * β - 1) *
      (Real.log (Real.sin x)) ^ k * (Real.log (Real.cos x)) ^ m) (Real.pi / 2)
      (a := 0) (b := Real.pi / 2)
  rw [sub_self, sub_zero] at h
  rw [← h]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  rw [Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub]; ring

private lemma hasDerivAt_betaLogIntegral_left (k m : ℕ) {α₀ β : ℝ} (hα₀ : 1 / 4 < α₀)
    (hβ : 1 / 4 < β) :
    HasDerivAt (fun α : ℝ ↦ betaLogIntegral k m α β)
      (2 * betaLogIntegral (k + 1) m α₀ β) α₀ := by
  let μ := volume.restrict (Ioo (0 : ℝ) (Real.pi / 2))
  let F : ℝ → ℝ → ℝ := fun α x ↦
    (Real.sin x) ^ (2 * α - 1) * (Real.cos x) ^ (2 * β - 1) *
      (Real.log (Real.sin x)) ^ k * (Real.log (Real.cos x)) ^ m
  let F' : ℝ → ℝ → ℝ := fun α x ↦ 2 * ((Real.sin x) ^ (2 * α - 1) * (Real.cos x) ^ (2 * β - 1) *
    (Real.log (Real.sin x)) ^ (k + 1) * (Real.log (Real.cos x)) ^ m)
  set C : ℝ := 2 * ((8 * (((k + 1 : ℕ) : ℝ) + 1)) ^ (k + 1) * (8 * ((m : ℝ) + 1)) ^ m)
  have heq_fn : (fun α : ℝ ↦ betaLogIntegral k m α β) = fun α : ℝ ↦ ∫ x, F α x ∂μ := by
    ext α; dsimp [betaLogIntegral, F, μ]
    rw [intervalIntegral.integral_of_le (by positivity), integral_Ioc_eq_integral_Ioo]
  have hrhs_eq : 2 * betaLogIntegral (k + 1) m α₀ β = ∫ x, F' α₀ x ∂μ := by
    dsimp [betaLogIntegral, F', μ]
    rw [intervalIntegral.integral_of_le (by positivity), integral_Ioc_eq_integral_Ioo,
      ← integral_const_mul]
  rw [heq_fn, hrhs_eq]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Ioi (1 / 4 : ℝ))
    (bound := fun x ↦ C * ((Real.sin x) ^ (-(5 / 8 : ℝ)) * (Real.cos x) ^ (-(5 / 8 : ℝ))))
    (Ioi_mem_nhds hα₀)
    (Eventually.of_forall fun α ↦ (by fun_prop : Measurable (F α)).aestronglyMeasurable)
    (integrableOn_sin_cos_rpow_log k m hα₀ hβ)
    (by fun_prop : Measurable (F' α₀)).aestronglyMeasurable ?_
    (integrableOn_sin_cos_neg_five_eighths.const_mul C) ?_).2
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx α (hα : 1 / 4 < α)
    have hb := sin_cos_rpow_log_bound (k + 1) m hα hβ hx
    dsimp only [F', C]
    rw [norm_mul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact (mul_le_mul_of_nonneg_left hb (by norm_num)).trans_eq (by ring)
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx α _
    have hs : 0 < Real.sin x :=
      Real.sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2, Real.pi_pos])
    have hexp : ∀ t : ℝ, (Real.sin x) ^ (2 * t - 1) =
        Real.exp (Real.log (Real.sin x) * (2 * t - 1)) := fun _ ↦ Real.rpow_def_of_pos hs _
    have hd_sin : HasDerivAt (fun t : ℝ ↦ (Real.sin x) ^ (2 * t - 1))
        ((Real.sin x) ^ (2 * α - 1) * (2 * Real.log (Real.sin x))) α := by
      have hlin : HasDerivAt (fun t : ℝ ↦ Real.log (Real.sin x) * (2 * t - 1))
          (2 * Real.log (Real.sin x)) α :=
        ((((hasDerivAt_id' α).const_mul 2).sub_const 1).const_mul
          (Real.log (Real.sin x))).congr_deriv (by ring)
      have hexp_d := (Real.hasDerivAt_exp (Real.log (Real.sin x) * (2 * α - 1))).comp α hlin
      rw [← hexp α] at hexp_d
      exact hexp_d.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ hexp t)
    dsimp only [F, F']
    exact (((hd_sin.mul_const _).mul_const _).mul_const _).congr_deriv (by rw [pow_succ]; ring)

/-! ### Polygamma Derivatives of the Beta Function and Lemma 5 `(i)`--`(ii)` -/

private lemma beta_eq_gamma_mul_div {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ProbabilityTheory.beta α β = Real.Gamma α * Real.Gamma β / Real.Gamma (α + β) := by
  rw [ProbabilityTheory.beta_eq_betaIntegralReal α β hα hβ,
    Complex.betaIntegral_eq_Gamma_mul_div (α : ℂ) (β : ℂ) (by simpa) (by simpa),
    ← Complex.ofReal_add, Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.Gamma_ofReal,
    ← Complex.ofReal_mul, ← Complex.ofReal_div, Complex.ofReal_re]

private lemma hasDerivAt_gamma_pos {x : ℝ} (hx : 0 < x) :
    HasDerivAt Real.Gamma (Real.Gamma x * Real.polygamma 0 x) x := by
  have hd_log := Real.hasDerivAt_log_Gamma (x := x) fun m ↦ by
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hd_exp := (Real.hasDerivAt_exp ((Real.log ∘ Real.Gamma) x)).comp x hd_log
  rw [Function.comp_apply, Real.exp_log (Real.Gamma_pos_of_pos hx),
    ← Real.polygamma_zero] at hd_exp
  refine hd_exp.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hx] with y hy
  exact (Real.exp_log (Real.Gamma_pos_of_pos hy)).symm

private lemma hasDerivAt_polygamma_pos (m : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (Real.polygamma m) (Real.polygamma (m + 1) x) x := by
  rw [Real.polygamma_succ]
  exact (Real.differentiableAt_polygamma m fun k ↦ by
    linarith [Nat.cast_nonneg (α := ℝ) k]).hasDerivAt

private lemma hasDerivAt_polygamma_add_const (m : ℕ) {α β : ℝ} (hab : 0 < α + β) :
    HasDerivAt (fun t : ℝ ↦ Real.polygamma m (t + β)) (Real.polygamma (m + 1) (α + β)) α := by
  have hlin : HasDerivAt (fun t : ℝ ↦ t + β) 1 α := (hasDerivAt_id' α).add_const β
  have hpg := hasDerivAt_polygamma_pos m hab
  exact (hpg.comp α hlin).congr_deriv (by ring)

private lemma hasDerivAt_beta_left {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    HasDerivAt (fun t : ℝ ↦ ProbabilityTheory.beta t β)
      (ProbabilityTheory.beta α β * (Real.polygamma 0 α - Real.polygamma 0 (α + β))) α := by
  have hab : 0 < α + β := add_pos hα hβ
  have hG_ne : Real.Gamma (α + β) ≠ 0 := (Real.Gamma_pos_of_pos hab).ne'
  have hd_num := (hasDerivAt_gamma_pos hα).mul_const (Real.Gamma β)
  have hlin : HasDerivAt (fun t : ℝ ↦ t + β) 1 α := (hasDerivAt_id' α).add_const β
  have hcomp := (hasDerivAt_gamma_pos hab).comp α hlin
  have hd_den : HasDerivAt (fun t : ℝ ↦ Real.Gamma (t + β))
      (Real.Gamma (α + β) * Real.polygamma 0 (α + β)) α :=
    hcomp.congr_deriv (by ring)
  have hd_div : HasDerivAt (fun t : ℝ ↦ Real.Gamma t * Real.Gamma β / Real.Gamma (t + β))
      (ProbabilityTheory.beta α β * (Real.polygamma 0 α - Real.polygamma 0 (α + β))) α :=
    (hd_num.div hd_den hG_ne).congr_deriv
      (by rw [beta_eq_gamma_mul_div hα hβ]; field_simp [hG_ne])
  refine hd_div.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hα] with t ht
  exact beta_eq_gamma_mul_div ht hβ

private lemma hasDerivAt_beta_left_two {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    HasDerivAt
      (fun t : ℝ ↦ ProbabilityTheory.beta t β * (Real.polygamma 0 t - Real.polygamma 0 (t + β)))
      (ProbabilityTheory.beta α β *
        ((Real.polygamma 0 α - Real.polygamma 0 (α + β)) ^ 2 +
          (Real.polygamma 1 α - Real.polygamma 1 (α + β)))) α := by
  have hd_d0 : HasDerivAt (fun t : ℝ ↦ Real.polygamma 0 t - Real.polygamma 0 (t + β))
      (Real.polygamma 1 α - Real.polygamma 1 (α + β)) α :=
    (hasDerivAt_polygamma_pos 0 hα).sub (hasDerivAt_polygamma_add_const 0 (add_pos hα hβ))
  exact ((hasDerivAt_beta_left hα hβ).mul hd_d0).congr_deriv (by ring)

private lemma hasDerivAt_beta_left_three {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    HasDerivAt
      (fun t : ℝ ↦ ProbabilityTheory.beta t β *
        ((Real.polygamma 0 t - Real.polygamma 0 (t + β)) ^ 2 +
          (Real.polygamma 1 t - Real.polygamma 1 (t + β))))
      (ProbabilityTheory.beta α β *
        ((Real.polygamma 0 α - Real.polygamma 0 (α + β)) ^ 3 +
          3 * (Real.polygamma 0 α - Real.polygamma 0 (α + β)) *
            (Real.polygamma 1 α - Real.polygamma 1 (α + β)) +
          (Real.polygamma 2 α - Real.polygamma 2 (α + β)))) α := by
  have hd_d0 : HasDerivAt (fun t : ℝ ↦ Real.polygamma 0 t - Real.polygamma 0 (t + β))
      (Real.polygamma 1 α - Real.polygamma 1 (α + β)) α :=
    (hasDerivAt_polygamma_pos 0 hα).sub (hasDerivAt_polygamma_add_const 0 (add_pos hα hβ))
  have hd_d1 : HasDerivAt (fun t : ℝ ↦ Real.polygamma 1 t - Real.polygamma 1 (t + β))
      (Real.polygamma 2 α - Real.polygamma 2 (α + β)) α :=
    (hasDerivAt_polygamma_pos 1 hα).sub (hasDerivAt_polygamma_add_const 1 (add_pos hα hβ))
  have hd_sq : HasDerivAt
      (fun t : ℝ ↦ (Real.polygamma 0 t - Real.polygamma 0 (t + β)) ^ 2 +
        (Real.polygamma 1 t - Real.polygamma 1 (t + β)))
      (2 * (Real.polygamma 0 α - Real.polygamma 0 (α + β)) *
          (Real.polygamma 1 α - Real.polygamma 1 (α + β)) +
        (Real.polygamma 2 α - Real.polygamma 2 (α + β))) α :=
    ((hd_d0.pow 2).add hd_d1).congr_deriv (by norm_num)
  exact ((hasDerivAt_beta_left hα hβ).mul hd_sq).congr_deriv (by ring)

private lemma beta_deriv_two_eq {α β : ℝ} (hα : 1 / 4 < α) (hβ : 1 / 4 < β) :
    ProbabilityTheory.beta α β *
        ((Real.polygamma 0 α - Real.polygamma 0 (α + β)) ^ 2 +
          (Real.polygamma 1 α - Real.polygamma 1 (α + β))) =
      8 * betaLogIntegral 2 0 α β := by
  have h0 : ∀ t > (1 / 4 : ℝ), 2 * betaLogIntegral 0 0 t β = ProbabilityTheory.beta t β :=
    fun t ht ↦ by
      rw [real_beta_eq_two_mul_integral_sin_cos (by linarith) (by linarith)]
      dsimp [betaLogIntegral]; congr 1; exact intervalIntegral.integral_congr fun _ _ ↦ by simp
  have h1 : ∀ t > (1 / 4 : ℝ), 4 * betaLogIntegral 1 0 t β =
      ProbabilityTheory.beta t β * (Real.polygamma 0 t - Real.polygamma 0 (t + β)) :=
    fun t ht ↦ by
      have hev : (fun s : ℝ ↦ 2 * betaLogIntegral 0 0 s β) =ᶠ[𝓝 t]
          fun s : ℝ ↦ ProbabilityTheory.beta s β := by
        filter_upwards [Ioi_mem_nhds ht] with s hs; exact h0 s hs
      have hu := ((hasDerivAt_beta_left (by linarith) (by linarith)).congr_of_eventuallyEq
        hev).unique ((hasDerivAt_betaLogIntegral_left 0 0 ht hβ).const_mul 2)
      linarith
  have hev : (fun t : ℝ ↦ 4 * betaLogIntegral 1 0 t β) =ᶠ[𝓝 α]
      fun t : ℝ ↦ ProbabilityTheory.beta t β *
        (Real.polygamma 0 t - Real.polygamma 0 (t + β)) := by
    filter_upwards [Ioi_mem_nhds hα] with t ht; exact h1 t ht
  have hu := ((hasDerivAt_beta_left_two (by linarith) (by linarith)).congr_of_eventuallyEq
    hev).unique ((hasDerivAt_betaLogIntegral_left 1 0 hα hβ).const_mul 4)
  linarith

private lemma beta_one_half_one_half : ProbabilityTheory.beta (1 / 2) (1 / 2) = Real.pi := by
  rw [beta_eq_gamma_mul_div (by norm_num) (by norm_num),
    show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.Gamma_one_half_eq, Real.Gamma_one, div_one,
    Real.mul_self_sqrt Real.pi_pos.le]

private lemma polygamma_zero_one_half_sub_one :
    Real.polygamma 0 (1 / 2) - Real.polygamma 0 1 = -2 * Real.log 2 := by
  rw [Real.polygamma_zero, Real.polygamma_zero, Real.digamma_one]
  have hc : Complex.digamma ((1 / 2 : ℝ) : ℂ) = (Real.digamma (1 / 2) : ℂ) :=
    Complex.digamma_ofReal
  have hrhs : Complex.digamma ((1 / 2 : ℝ) : ℂ) =
      (((-2 * Real.log 2 - Real.eulerMascheroniConstant : ℝ) : ℂ)) := by
    rw [show ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) by norm_num, Complex.digamma_one_half,
      show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 2)]
    push_cast; ring
  have hre : Real.digamma (1 / 2) = -2 * Real.log 2 - Real.eulerMascheroniConstant :=
    Complex.ofReal_injective (hc.symm.trans hrhs)
  linarith

private lemma polygamma_two_one : Real.polygamma 2 1 = -2 * (riemannZeta 3).re := by
  have h := real_polygamma_nat_add_one (m := 2) (by norm_num) 0
  rw [Nat.cast_zero, zero_add, Harmonic.genHarmonic_zero_left, sub_zero] at h
  norm_num at h; linarith

private lemma polygamma_two_one_half : Real.polygamma 2 (1 / 2) = -14 * (riemannZeta 3).re := by
  have h := Real.two_pow_mul_polygamma_two_mul_of_pos (m := 2) (by norm_num)
    (x := 1 / 2) (by norm_num)
  rw [show (2 : ℝ) * (1 / 2) = 1 by norm_num, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num,
    polygamma_two_one] at h
  norm_num at h; linarith

/-- Closed-form evaluation of the cubic log-sine integral on $[0, \pi / 2]$:
$$\int_0^{\pi/2} \ln^3(\sin x)\,dx
  = -\frac{3\pi}{4}\zeta(3) - \frac{\pi^3}{8}\ln(2) - \frac{\pi}{2}\ln^3(2).$$ -/
theorem lemma5_i :
    ∫ x in (0 : ℝ)..(Real.pi / 2), (Real.log (Real.sin x)) ^ 3 =
      -3 * Real.pi / 4 * (riemannZeta 3).re - Real.pi ^ 3 / 8 * Real.log 2 -
        Real.pi / 2 * (Real.log 2) ^ 3 := by
  have hd1 := hasDerivAt_beta_left_three (α := 1 / 2) (β := 1 / 2) (by norm_num) (by norm_num)
  have hd2 := (hasDerivAt_betaLogIntegral_left 2 0 (by norm_num : (1 / 4 : ℝ) < 1 / 2)
    (by norm_num : (1 / 4 : ℝ) < 1 / 2)).const_mul 8
  have hev : (fun t : ℝ ↦ 8 * betaLogIntegral 2 0 t (1 / 2)) =ᶠ[𝓝 (1 / 2)]
      fun t : ℝ ↦ ProbabilityTheory.beta t (1 / 2) *
        ((Real.polygamma 0 t - Real.polygamma 0 (t + 1 / 2)) ^ 2 +
          (Real.polygamma 1 t - Real.polygamma 1 (t + 1 / 2))) := by
    filter_upwards [Ioi_mem_nhds (by norm_num : (1 / 4 : ℝ) < 1 / 2)] with t ht
    exact (beta_deriv_two_eq ht (by norm_num)).symm
  have h3 := (hd1.congr_of_eventuallyEq hev).unique hd2
  have hb_int : betaLogIntegral 3 0 (1 / 2) (1 / 2) =
      ∫ x in (0 : ℝ)..(Real.pi / 2), (Real.log (Real.sin x)) ^ 3 := by
    dsimp [betaLogIntegral]; exact intervalIntegral.integral_congr fun _ _ ↦ by norm_num
  rw [hb_int, beta_one_half_one_half, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num,
    polygamma_zero_one_half_sub_one, Real.polygamma_one_one_half, Real.polygamma_one_one,
    polygamma_two_one_half, polygamma_two_one] at h3
  linarith

/-- Closed-form evaluation of the mixed cubic log-sine-cosine integral on $[0, \pi / 2]$:
$$\int_0^{\pi/2} \ln(\sin x)\ln^2(\cos x)\,dx
  = \frac{\pi}{8}\zeta(3) - \frac{\pi}{2}\ln^3(2).$$ -/
theorem lemma5_ii :
    ∫ x in (0 : ℝ)..(Real.pi / 2), Real.log (Real.sin x) * (Real.log (Real.cos x)) ^ 2 =
      Real.pi / 8 * (riemannZeta 3).re - Real.pi / 2 * (Real.log 2) ^ 3 := by
  have hd_u : HasDerivAt
      (fun t : ℝ ↦ Real.polygamma 0 (1 / 2) - Real.polygamma 0 (t + 1 / 2))
      (-Real.polygamma 1 (1 / 2 + 1 / 2)) (1 / 2) :=
    ((hasDerivAt_const (1 / 2 : ℝ) (Real.polygamma 0 (1 / 2))).sub
      (hasDerivAt_polygamma_add_const 0 (by norm_num : (0 : ℝ) < 1 / 2 + 1 / 2))).congr_deriv
      (by norm_num)
  have hd_v : HasDerivAt
      (fun t : ℝ ↦ Real.polygamma 1 (1 / 2) - Real.polygamma 1 (t + 1 / 2))
      (-Real.polygamma 2 (1 / 2 + 1 / 2)) (1 / 2) :=
    ((hasDerivAt_const (1 / 2 : ℝ) (Real.polygamma 1 (1 / 2))).sub
      (hasDerivAt_polygamma_add_const 1 (by norm_num : (0 : ℝ) < 1 / 2 + 1 / 2))).congr_deriv
      (by norm_num)
  have hd_uv : HasDerivAt
      (fun t : ℝ ↦ (Real.polygamma 0 (1 / 2) - Real.polygamma 0 (t + 1 / 2)) ^ 2 +
        (Real.polygamma 1 (1 / 2) - Real.polygamma 1 (t + 1 / 2)))
      (-2 * (Real.polygamma 0 (1 / 2) - Real.polygamma 0 (1 / 2 + 1 / 2)) *
          Real.polygamma 1 (1 / 2 + 1 / 2) -
        Real.polygamma 2 (1 / 2 + 1 / 2)) (1 / 2) :=
    ((hd_u.pow 2).add hd_v).congr_deriv (by norm_num; ring)
  have hd_lhs := (hasDerivAt_beta_left (α := 1 / 2) (β := 1 / 2) (by norm_num) (by norm_num)).mul
    hd_uv
  have hd_rhs := (hasDerivAt_betaLogIntegral_left 0 2 (by norm_num : (1 / 4 : ℝ) < 1 / 2)
    (by norm_num : (1 / 4 : ℝ) < 1 / 2)).const_mul 8
  have hev : (fun t : ℝ ↦ 8 * betaLogIntegral 0 2 t (1 / 2)) =ᶠ[𝓝 (1 / 2)]
      fun t : ℝ ↦ ProbabilityTheory.beta t (1 / 2) *
        ((Real.polygamma 0 (1 / 2) - Real.polygamma 0 (t + 1 / 2)) ^ 2 +
          (Real.polygamma 1 (1 / 2) - Real.polygamma 1 (t + 1 / 2))) := by
    filter_upwards [Ioi_mem_nhds (by norm_num : (1 / 4 : ℝ) < 1 / 2)] with t ht
    have hu := (beta_deriv_two_eq (by norm_num : (1 / 4 : ℝ) < 1 / 2) ht).symm
    rwa [ProbabilityTheory.beta_comm (1 / 2) t, add_comm (1 / 2 : ℝ) t,
      betaLogIntegral_symm 2 0 (1 / 2) t] at hu
  have h3 := (hd_lhs.congr_of_eventuallyEq hev).unique hd_rhs
  have hb_int : betaLogIntegral 1 2 (1 / 2) (1 / 2) =
      ∫ x in (0 : ℝ)..(Real.pi / 2), Real.log (Real.sin x) * (Real.log (Real.cos x)) ^ 2 := by
    dsimp [betaLogIntegral]; exact intervalIntegral.integral_congr fun _ _ ↦ by norm_num
  rw [hb_int, beta_one_half_one_half, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num,
    polygamma_zero_one_half_sub_one, Real.polygamma_one_one_half, Real.polygamma_one_one,
    polygamma_two_one] at h3
  linarith

/-! ### Double-Integral Representation (`(2.1)`) -/

private lemma image_arctan_Ioi : Real.arctan '' Ioi (0 : ℝ) = Ioo (0 : ℝ) (Real.pi / 2) := by
  ext y; simp only [mem_image, mem_Ioi, mem_Ioo]
  exact ⟨fun ⟨u, hu, h⟩ ↦ h ▸ ⟨Real.arctan_pos.mpr hu, Real.arctan_lt_pi_div_two u⟩,
    fun ⟨hy0, hy1⟩ ↦ ⟨Real.tan y, Real.tan_pos_of_pos_of_lt_pi_div_two hy0 hy1,
      Real.arctan_tan (by linarith [Real.pi_pos]) hy1⟩⟩

private lemma image_sqrt_Ioi : Real.sqrt '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
  ext u; simp only [mem_image, mem_Ioi]
  exact ⟨fun ⟨x, hx, h⟩ ↦ h ▸ Real.sqrt_pos.mpr hx,
    fun hu ↦ ⟨u ^ 2, sq_pos_of_pos hu, Real.sqrt_sq hu.le⟩⟩

private lemma injOn_sqrt_Ioi : InjOn Real.sqrt (Ioi (0 : ℝ)) := fun _ hx _ hy hxy ↦ by
  have hsq := congrArg (· ^ 2) hxy
  rwa [Real.sq_sqrt (le_of_lt hx), Real.sq_sqrt (le_of_lt hy)] at hsq

private lemma hasDerivWithinAt_sqrt_Ioi :
    ∀ x ∈ Ioi (0 : ℝ), HasDerivWithinAt Real.sqrt (1 / (2 * Real.sqrt x)) (Ioi (0 : ℝ)) x :=
  fun _ hx ↦ (Real.hasDerivAt_sqrt (ne_of_gt hx)).hasDerivWithinAt

private lemma integral_one_div_one_add_sq_mul {x : ℝ} (hx : 0 < x) :
    ∫ t in (0 : ℝ)..1, 1 / (1 + t ^ 2 * x) = Real.arctan (Real.sqrt x) / Real.sqrt x := by
  have hsx_ne : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
  have hd : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ Real.arctan (Real.sqrt x * s) / Real.sqrt x)
        (1 / (1 + t ^ 2 * x)) t := fun t _ ↦ by
    have ha := ((Real.hasDerivAt_arctan (Real.sqrt x * t)).comp t
      (((hasDerivAt_id' t).const_mul (Real.sqrt x)).congr_deriv (by ring))).div_const
        (Real.sqrt x)
    exact ha.congr_deriv (by rw [mul_pow, Real.sq_sqrt hx.le]; field_simp [hsx_ne])
  have hcont : Continuous (fun t : ℝ ↦ 1 / (1 + t ^ 2 * x)) :=
    continuous_const.div (by fun_prop) fun _ ↦ ne_of_gt (by positivity)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable 0 1)]; simp

private lemma integrable_tan_double_kernel :
    Integrable
      (Function.uncurry fun t x : ℝ ↦ (Real.log x) ^ 3 / ((1 + x) * (1 + t ^ 2 * x)))
      ((volume.restrict (uIoc (0 : ℝ) 1)).prod (volume.restrict (Ioi (0 : ℝ)))) := by
  rw [integrable_prod_iff' (by fun_prop : Measurable _).aestronglyMeasurable]
  refine ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (_ : 0 < x)
    rw [uIoc_of_le zero_le_one]
    have hcont : Continuous (fun t : ℝ ↦ (Real.log x) ^ 3 / ((1 + x) * (1 + t ^ 2 * x))) :=
      continuous_const.div (by fun_prop) fun _ ↦ ne_of_gt (by positivity)
    exact hcont.integrableOn_Ioc
  · have htan_norm : IntegrableOn (fun θ : ℝ ↦ |θ * (Real.log (Real.tan θ)) ^ 3|)
        (Ioo (0 : ℝ) (Real.pi / 2)) :=
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le (by positivity)).mp
        intervalIntegrable_mul_log_tan_cube).norm
    let φ : ℝ → ℝ := Real.arctan ∘ Real.sqrt
    have hφ_img : φ '' Ioi (0 : ℝ) = Ioo (0 : ℝ) (Real.pi / 2) := by
      rw [image_comp, image_sqrt_Ioi, image_arctan_Ioi]
    have hφ_inj : InjOn φ (Ioi (0 : ℝ)) :=
      Real.arctan_injective.injOn.comp injOn_sqrt_Ioi (mapsTo_image Real.sqrt (Ioi 0))
    have hφ_deriv : ∀ x ∈ Ioi (0 : ℝ),
        HasDerivWithinAt φ (1 / (2 * Real.sqrt x * (1 + x))) (Ioi (0 : ℝ)) x := fun x hx ↦ by
      have hsx : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
      exact ((Real.hasDerivAt_arctan (Real.sqrt x)).comp_hasDerivWithinAt x
        (hasDerivWithinAt_sqrt_Ioi x hx)).congr_deriv
        (by rw [Real.sq_sqrt hx.le]; field_simp [hsx.ne'])
    rw [← hφ_img, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
      hφ_deriv hφ_inj] at htan_norm
    refine IntegrableOn.congr_fun (htan_norm.const_mul 16) (fun x (hx : 0 < x) ↦ ?_)
      measurableSet_Ioi
    have hsx : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
    rw [uIoc_of_le zero_le_one]
    have hinner : ∫ t in Ioc (0 : ℝ) 1, ‖(Real.log x) ^ 3 / ((1 + x) * (1 + t ^ 2 * x))‖ =
        |Real.log x| ^ 3 / (1 + x) * (Real.arctan (Real.sqrt x) / Real.sqrt x) := by
      rw [← intervalIntegral.integral_of_le zero_le_one, ← integral_one_div_one_add_sq_mul hx,
        ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      rw [Real.norm_eq_abs, abs_div, abs_pow,
        abs_of_pos (by positivity : 0 < (1 + x) * (1 + t ^ 2 * x)),
        div_mul_eq_div_mul_one_div]
    dsimp only [Function.uncurry]
    rw [hinner]; dsimp only [φ, Function.comp_apply]
    rw [abs_of_pos (by positivity), smul_eq_mul, Real.tan_arctan, Real.log_sqrt hx.le,
      abs_mul, abs_of_pos (Real.arctan_pos.mpr hsx), abs_pow, abs_div,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    field_simp [hsx.ne']; ring

/-- Double-integral representation of $\int_0^{\pi/2} x\ln^3(\tan x)\,dx$:
$$\int_0^{\pi/2} x\ln^3(\tan x)\,dx
  = \frac{1}{16} \int_0^1 \int_0^\infty \frac{\ln^3(x)}{(1 + x)(1 + t^2 x)}\,dx\,dt.$$ -/
theorem eq_2_1 :
    ∫ x in (0 : ℝ)..(Real.pi / 2), x * (Real.log (Real.tan x)) ^ 3 =
      1 / 16 * ∫ t in (0 : ℝ)..1,
        ∫ x in Set.Ioi (0 : ℝ), (Real.log x) ^ 3 / ((1 + x) * (1 + t ^ 2 * x)) := by
  have hstep1 : ∫ x in (0 : ℝ)..(Real.pi / 2), x * (Real.log (Real.tan x)) ^ 3 =
      ∫ u in Ioi (0 : ℝ), (Real.log u) ^ 3 * Real.arctan u / (1 + u ^ 2) := by
    rw [intervalIntegral.integral_of_le (by positivity), integral_Ioc_eq_integral_Ioo,
      ← image_arctan_Ioi, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
        (fun u _ ↦ (Real.hasDerivAt_arctan u).hasDerivWithinAt) Real.arctan_injective.injOn]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    rw [abs_of_pos (by positivity), smul_eq_mul, Real.tan_arctan]; ring
  have hstep2 : ∫ u in Ioi (0 : ℝ), (Real.log u) ^ 3 * Real.arctan u / (1 + u ^ 2) =
      1 / 16 * ∫ x in Ioi (0 : ℝ),
        ∫ t in (0 : ℝ)..1, (Real.log x) ^ 3 / ((1 + x) * (1 + t ^ 2 * x)) := by
    conv_lhs =>
      rw [← image_sqrt_Ioi, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
        hasDerivWithinAt_sqrt_Ioi injOn_sqrt_Ioi]
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
    have hsx : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
    have hinter : ∫ t in (0 : ℝ)..1, (Real.log x) ^ 3 / ((1 + x) * (1 + t ^ 2 * x)) =
        (Real.log x) ^ 3 / (1 + x) * (Real.arctan (Real.sqrt x) / Real.sqrt x) := by
      rw [← integral_one_div_one_add_sq_mul hx, ← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun _ _ ↦ div_mul_eq_div_mul_one_div _ _ _
    rw [hinter, abs_of_pos (by positivity), smul_eq_mul, Real.sq_sqrt hx.le,
      Real.log_sqrt hx.le, div_pow]
    norm_num; field_simp [hsx.ne']; ring
  rw [hstep1, hstep2, ← intervalIntegral_integral_swap integrable_tan_double_kernel]

/-! ### Trilogarithm Inversion, Inner Integral Evaluation, and Lemma 5 `(iii)` -/

private lemma integrableOn_log_pow_div_quad {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (k : ℕ) :
    IntegrableOn (fun x : ℝ ↦ (Real.log x) ^ k / ((a + x) * (1 + b * x))) (Ioi (0 : ℝ)) := by
  have hexp_img : Real.exp '' univ = Ioi (0 : ℝ) := Real.range_exp ▸ image_univ
  rw [← hexp_img, integrableOn_image_iff_integrableOn_abs_deriv_smul MeasurableSet.univ
    (fun u _ ↦ (Real.hasDerivAt_exp u).hasDerivWithinAt) Real.exp_injective.injOn,
    show (univ : Set ℝ) = Iic (0 : ℝ) ∪ Ioi (0 : ℝ) from Iic_union_Ioi.symm, integrableOn_union]
  have hgamma : IntegrableOn (fun v : ℝ ↦ v ^ k * Real.exp (-v)) (Ioi (0 : ℝ)) := by
    refine IntegrableOn.congr_fun
      ((MultipleZeta.integrableOn_arakawaKanekoIntegrand 0 k).const_mul (k.factorial : ℝ))
      (fun _ _ ↦ ?_) measurableSet_Ioi
    rw [MultipleZeta.arakawaKanekoIntegrand_def, pow_zero, mul_one]
    have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    field_simp [hfac]
  refine ⟨?_, ?_⟩
  · have hneg_img : (fun v : ℝ ↦ -v) '' Ioi (0 : ℝ) = Iio (0 : ℝ) := by
      ext u; simp only [mem_image, mem_Ioi, mem_Iio]
      exact ⟨fun ⟨v, hv, hvu⟩ ↦ by linarith, fun hu ↦ ⟨-u, by linarith, neg_neg u⟩⟩
    rw [integrableOn_Iic_iff_integrableOn_Iio, ← hneg_img,
      integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
        (fun v _ ↦ (hasDerivAt_neg v).hasDerivWithinAt) neg_injective.injOn]
    refine (hgamma.const_mul (1 / a)).mono' (by fun_prop : Measurable _).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v (hv : 0 < v)
    rw [abs_neg, abs_one, one_smul, abs_of_pos (Real.exp_pos (-v)), smul_eq_mul,
      Real.log_exp, Real.norm_eq_abs, abs_mul, abs_div, abs_pow,
      abs_of_pos (Real.exp_pos (-v)), abs_neg, abs_of_pos hv,
      abs_of_pos (by positivity : 0 < (a + Real.exp (-v)) * (1 + b * Real.exp (-v)))]
    have hden : a ≤ (a + Real.exp (-v)) * (1 + b * Real.exp (-v)) :=
      calc a ≤ a + ((1 + a * b) * Real.exp (-v) + b * (Real.exp (-v)) ^ 2) :=
            le_add_of_nonneg_right (by positivity)
        _ = (a + Real.exp (-v)) * (1 + b * Real.exp (-v)) := by ring
    calc Real.exp (-v) * (v ^ k / ((a + Real.exp (-v)) * (1 + b * Real.exp (-v))))
        = v ^ k * Real.exp (-v) / ((a + Real.exp (-v)) * (1 + b * Real.exp (-v))) := by ring
      _ ≤ v ^ k * Real.exp (-v) / a := div_le_div_of_nonneg_left (by positivity) ha hden
      _ = 1 / a * (v ^ k * Real.exp (-v)) := by ring
  · refine (hgamma.const_mul (1 / b)).mono' (by fun_prop : Measurable _).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
    rw [abs_of_pos (Real.exp_pos u), smul_eq_mul, Real.log_exp, Real.norm_eq_abs,
      abs_mul, abs_div, abs_pow, abs_of_pos (Real.exp_pos u), abs_of_pos hu,
      abs_of_pos (by positivity : 0 < (a + Real.exp u) * (1 + b * Real.exp u))]
    have hden : b * Real.exp u * Real.exp u ≤ (a + Real.exp u) * (1 + b * Real.exp u) :=
      calc b * Real.exp u * Real.exp u
          ≤ (a + (1 + a * b) * Real.exp u) + b * Real.exp u * Real.exp u :=
            le_add_of_nonneg_left (by positivity)
        _ = (a + Real.exp u) * (1 + b * Real.exp u) := by ring
    have he_ne : Real.exp u ≠ 0 := (Real.exp_pos u).ne'
    calc Real.exp u * (u ^ k / ((a + Real.exp u) * (1 + b * Real.exp u)))
        = u ^ k * Real.exp u / ((a + Real.exp u) * (1 + b * Real.exp u)) := by ring
      _ ≤ u ^ k * Real.exp u / (b * Real.exp u * Real.exp u) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hden
      _ = 1 / b * (u ^ k * Real.exp (-u)) := by rw [Real.exp_neg]; field_simp [hb.ne', he_ne]

private lemma image_inv_Ioi : (fun x : ℝ ↦ x⁻¹) '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
  ext y; simp only [mem_image, mem_Ioi]
  exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ inv_pos.mpr hx, fun hy ↦ ⟨y⁻¹, inv_pos.mpr hy, inv_inv y⟩⟩

private lemma image_inv_Ioo_zero_one : (fun x : ℝ ↦ x⁻¹) '' Ioo (0 : ℝ) 1 = Ioi (1 : ℝ) := by
  ext y; simp only [mem_image, mem_Ioo, mem_Ioi]
  exact ⟨fun ⟨x, ⟨hx0, hx1⟩, h⟩ ↦ h ▸ (one_lt_inv₀ hx0).mpr hx1,
    fun hy1 ↦ ⟨y⁻¹, ⟨inv_pos.mpr (by linarith), inv_lt_one_of_one_lt₀ hy1⟩, inv_inv y⟩⟩

private lemma hasDerivWithinAt_inv_pos {s : Set ℝ} (hs : ∀ x ∈ s, 0 < x) :
    ∀ x ∈ s, HasDerivWithinAt (fun u : ℝ ↦ u⁻¹) (-(x ^ 2)⁻¹) s x :=
  fun x hx ↦ (hasDerivAt_inv (hs x hx).ne').hasDerivWithinAt

private lemma inner_integral_split_unit {t : ℝ} (ht0 : 0 < t) :
    ∫ x in Ioi (0 : ℝ), (Real.log x) ^ 3 / ((1 + x) * (1 + t ^ 2 * x)) =
      -6 * Real.log t * (∫ x in (0 : ℝ)..1, (Real.log x) ^ 2 / ((t + x) * (1 + t * x))) -
        2 * (Real.log t) ^ 3 * (∫ x in (0 : ℝ)..1, 1 / ((t + x) * (1 + t * x))) := by
  have hscale_img : (fun y : ℝ ↦ y / t) '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext x; simp only [mem_image, mem_Ioi]
    exact ⟨fun ⟨y, hy, hxy⟩ ↦ hxy ▸ div_pos hy ht0,
      fun hx ↦ ⟨x * t, mul_pos hx ht0, mul_div_cancel_right₀ x ht0.ne'⟩⟩
  have hscale_inj : InjOn (fun y : ℝ ↦ y / t) (Ioi (0 : ℝ)) :=
    fun _ _ _ _ h ↦ (div_left_inj₀ ht0.ne').mp h
  have hscale_deriv : ∀ y ∈ Ioi (0 : ℝ),
      HasDerivWithinAt (fun u : ℝ ↦ u / t) (1 / t) (Ioi (0 : ℝ)) y :=
    fun y _ ↦ ((hasDerivAt_id' y).div_const t).hasDerivWithinAt
  have h1 : ∫ x in Ioi (0 : ℝ), (Real.log x) ^ 3 / ((1 + x) * (1 + t ^ 2 * x)) =
      ∫ y in Ioi (0 : ℝ), (Real.log (y / t)) ^ 3 / ((t + y) * (1 + t * y)) := by
    conv_lhs =>
      rw [← hscale_img, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
        hscale_deriv hscale_inj]
    refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
    rw [abs_of_pos (by positivity), smul_eq_mul]; field_simp [ht0.ne']
  have h2 : ∫ y in Ioi (0 : ℝ), (Real.log (y / t)) ^ 3 / ((t + y) * (1 + t * y)) =
      ∫ z in Ioi (0 : ℝ), -((Real.log (z * t)) ^ 3) / ((t + z) * (1 + t * z)) := by
    conv_lhs =>
      rw [← image_inv_Ioi, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
        (hasDerivWithinAt_inv_pos fun _ hx ↦ hx) inv_injective.injOn]
    refine setIntegral_congr_fun measurableSet_Ioi fun z (hz : 0 < z) ↦ ?_
    have hlog_inv : Real.log (z⁻¹ / t) = -Real.log (z * t) := by
      rw [show z⁻¹ / t = (z * t)⁻¹ by field_simp [hz.ne', ht0.ne'], Real.log_inv]
    rw [abs_neg, abs_of_pos (by positivity), smul_eq_mul, hlog_inv]
    field_simp [hz.ne', ht0.ne']; ring
  have h3 : ∫ x in Ioi (0 : ℝ), (Real.log x) ^ 3 / ((1 + x) * (1 + t ^ 2 * x)) =
      -3 * Real.log t * (∫ z in Ioi (0 : ℝ), (Real.log z) ^ 2 / ((t + z) * (1 + t * z))) -
        (Real.log t) ^ 3 * (∫ z in Ioi (0 : ℝ), 1 / ((t + z) * (1 + t * z))) := by
    have hint2 := integrableOn_log_pow_div_quad ht0 ht0 2
    have hint0 := integrableOn_log_pow_div_quad ht0 ht0 0
    have hsum : ∫ z in Ioi (0 : ℝ),
        ((Real.log (z / t)) ^ 3 / ((t + z) * (1 + t * z)) +
          -((Real.log (z * t)) ^ 3) / ((t + z) * (1 + t * z))) =
        2 * ((-3 * Real.log t) *
            (∫ z in Ioi (0 : ℝ), (Real.log z) ^ 2 / ((t + z) * (1 + t * z))) -
          (Real.log t) ^ 3 * (∫ z in Ioi (0 : ℝ), 1 / ((t + z) * (1 + t * z)))) := by
      have hcongr : ∫ z in Ioi (0 : ℝ),
          ((Real.log (z / t)) ^ 3 / ((t + z) * (1 + t * z)) +
            -((Real.log (z * t)) ^ 3) / ((t + z) * (1 + t * z))) =
          ∫ z in Ioi (0 : ℝ),
            ((-6 * Real.log t) * ((Real.log z) ^ 2 / ((t + z) * (1 + t * z))) -
              2 * (Real.log t) ^ 3 * ((Real.log z) ^ 0 / ((t + z) * (1 + t * z)))) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun z (hz : 0 < z) ↦ ?_
        rw [Real.log_div hz.ne' ht0.ne', Real.log_mul hz.ne' ht0.ne', pow_zero]; ring
      rw [hcongr, integral_sub (hint2.const_mul _) (hint0.const_mul _),
        integral_const_mul, integral_const_mul]
      simp only [pow_zero]; ring
    have hintA : IntegrableOn (fun z : ℝ ↦ (Real.log (z / t)) ^ 3 / ((t + z) * (1 + t * z)))
        (Ioi (0 : ℝ)) := IntegrableOn.congr_fun
      ((((integrableOn_log_pow_div_quad ht0 ht0 3).sub
        ((integrableOn_log_pow_div_quad ht0 ht0 2).const_mul (3 * Real.log t))).add
        ((integrableOn_log_pow_div_quad ht0 ht0 1).const_mul (3 * (Real.log t) ^ 2))).sub
        ((integrableOn_log_pow_div_quad ht0 ht0 0).const_mul ((Real.log t) ^ 3)))
      (fun z (hz : 0 < z) ↦ by
        dsimp only [Pi.sub_apply, Pi.add_apply]
        rw [Real.log_div hz.ne' ht0.ne', pow_one, pow_zero]; ring)
      measurableSet_Ioi
    have hintB : IntegrableOn (fun z : ℝ ↦ -((Real.log (z * t)) ^ 3) / ((t + z) * (1 + t * z)))
        (Ioi (0 : ℝ)) := IntegrableOn.congr_fun
      ((((integrableOn_log_pow_div_quad ht0 ht0 3).neg.sub
        ((integrableOn_log_pow_div_quad ht0 ht0 2).const_mul (3 * Real.log t))).sub
        ((integrableOn_log_pow_div_quad ht0 ht0 1).const_mul (3 * (Real.log t) ^ 2))).sub
        ((integrableOn_log_pow_div_quad ht0 ht0 0).const_mul ((Real.log t) ^ 3)))
      (fun z (hz : 0 < z) ↦ by
        dsimp only [Pi.sub_apply, Pi.neg_apply]
        rw [Real.log_mul hz.ne' ht0.ne', pow_one, pow_zero]; ring)
      measurableSet_Ioi
    rw [integral_add hintA hintB, ← h2, ← h1] at hsum; linarith
  have hsplit_even : ∀ m : ℕ,
      ∫ z in Ioi (0 : ℝ), (Real.log z) ^ (2 * m) / ((t + z) * (1 + t * z)) =
        2 * ∫ x in (0 : ℝ)..1, (Real.log x) ^ (2 * m) / ((t + x) * (1 + t * x)) := fun m ↦ by
    have huni : Ioi (0 : ℝ) = Ioc (0 : ℝ) 1 ∪ Ioi (1 : ℝ) :=
      (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
    have hint := integrableOn_log_pow_div_quad ht0 ht0 (2 * m)
    rw [huni] at hint ⊢
    rw [setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hint.mono_set subset_union_left) (hint.mono_set subset_union_right),
      ← intervalIntegral.integral_of_le zero_le_one]
    have htail : ∫ z in Ioi (1 : ℝ), (Real.log z) ^ (2 * m) / ((t + z) * (1 + t * z)) =
        ∫ x in (0 : ℝ)..1, (Real.log x) ^ (2 * m) / ((t + x) * (1 + t * x)) := by
      rw [← image_inv_Ioo_zero_one,
        integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
          (hasDerivWithinAt_inv_pos fun _ hx ↦ hx.1) inv_injective.injOn,
        intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
      have hx0 : 0 < x := hx.1
      rw [abs_neg, abs_of_pos (by positivity), smul_eq_mul, Real.log_inv,
        show (-Real.log x) ^ (2 * m) = (Real.log x) ^ (2 * m) by rw [pow_mul, neg_sq, ← pow_mul]]
      field_simp [hx0.ne', ht0.ne']; ring
    rw [htail]; ring
  have hs2 := hsplit_even 1
  have hs0 := hsplit_even 0
  simp only [Nat.mul_one, Nat.mul_zero, pow_zero] at hs2 hs0
  rw [h3, hs2, hs0]; ring

private lemma hasDerivAt_log_one_add_mul_right {u x : ℝ} (h : 1 + u * x ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ Real.log (1 + u * t)) (u / (1 + u * x)) x :=
  ((((hasDerivAt_id' x).const_mul u).const_add 1).congr_deriv (by ring)).log h

private lemma hasDerivAt_log_one_add_mul_left {u x : ℝ} (h : 1 + u * x ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ Real.log (1 + t * x)) (x / (1 + u * x)) u :=
  ((((hasDerivAt_id' u).mul_const x).const_add 1).congr_deriv (by ring)).log h

private lemma polylog_two_neg_re {u : ℝ} (hu : 0 < u) :
    (TauCeti.Polylog.polylog 2 (-u : ℂ)).re =
      -∫ x in (0 : ℝ)..1, Real.log (1 + u * x) / x := by
  have hp := TauCeti.Polylog.polylog_nat_add_two 0 (-u : ℂ)
  simp only [Nat.zero_add, Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_mul] at hp
  norm_num at hp
  have hcongr : ∫ x : ℝ in (0 : ℝ)..1, -Complex.log (1 + (x : ℂ) * (u : ℂ)) / (x : ℂ) =
      (((-∫ x in (0 : ℝ)..1, Real.log (1 + u * x) / x : ℝ) : ℂ)) := by
    rw [Complex.ofReal_neg, ← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards with x hx_mem
    rw [uIoc_of_le zero_le_one] at hx_mem
    have hx_pos : 0 < x := hx_mem.1
    rw [show (1 : ℂ) + (x : ℂ) * (u : ℂ) = ((1 + u * x : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_log (by positivity)]
    push_cast; ring
  rw [hp, hcongr, Complex.ofReal_re]

private lemma polylog_three_neg_re {u : ℝ} (hu : 0 < u) :
    (TauCeti.Polylog.polylog 3 (-u : ℂ)).re =
      ∫ x in (0 : ℝ)..1, Real.log x * Real.log (1 + u * x) / x := by
  have hp := TauCeti.Polylog.polylog_nat_add_two 1 (-u : ℂ)
  simp only [Nat.reduceAdd, Nat.factorial_one, Nat.cast_one, inv_one, pow_one, one_mul] at hp
  norm_num at hp
  have hcongr : ∫ x : ℝ in (0 : ℝ)..1,
        (Real.log x : ℂ) * Complex.log (1 + (x : ℂ) * (u : ℂ)) / (x : ℂ) =
      (((∫ x in (0 : ℝ)..1, Real.log x * Real.log (1 + u * x) / x : ℝ) : ℂ)) := by
    rw [← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards with x hx_mem
    rw [uIoc_of_le zero_le_one] at hx_mem
    have hx_pos : 0 < x := hx_mem.1
    rw [show (1 : ℂ) + (x : ℂ) * (u : ℂ) = ((1 + u * x : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_log (by positivity)]
    push_cast; ring
  rw [hp, hcongr, Complex.ofReal_re]

private lemma intervalIntegrable_log_pow_div_one_add_mul {u : ℝ} (hu : 0 < u) (m : ℕ) :
    IntervalIntegrable (fun x : ℝ ↦ (Real.log x) ^ m / (1 + u * x)) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
  rcases m with _ | m
  · refine (integrableOn_const (C := 1) (hs := measure_Ioo_lt_top.ne)).mono'
      (by fun_prop : Measurable _).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hx0 : 0 < x := hx.1
    rw [pow_zero, Real.norm_eq_abs, abs_div, abs_one,
      abs_of_pos (by positivity : 0 < 1 + u * x)]
    exact div_le_one_of_le₀ (by linarith [mul_pos hu hx0]) (by positivity)
  · refine (integrableOn_real_polygamma_unitInterval (m := m + 1) (by omega)
      (z := 1) zero_lt_one).norm.mono' (by fun_prop : Measurable _).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hx0 : 0 < x := hx.1
    have hx1 : x < 1 := hx.2
    rw [sub_self, Real.rpow_zero, one_mul, norm_div, norm_div,
      Real.norm_of_nonneg (by positivity : 0 ≤ 1 + u * x),
      Real.norm_of_nonneg (sub_pos.mpr hx1).le]
    exact div_le_div_of_nonneg_left (norm_nonneg _) (sub_pos.mpr hx1)
      (by linarith [mul_pos hu hx0])

private lemma intervalIntegrable_log_pow_mul_log_one_add_div {u : ℝ} (hu : 0 < u) (k : ℕ) :
    IntervalIntegrable (fun x : ℝ ↦ (Real.log x) ^ k * Real.log (1 + u * x) / x) volume 0 1 := by
  have hbase := (intervalIntegrable_log_pow_div_one_add_mul hu k).const_mul (u * (1 + u))
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at hbase ⊢
  refine hbase.norm.mono' (by fun_prop : Measurable _).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  have hx0 : 0 < x := hx.1
  have hx1 : x < 1 := hx.2
  have hlog_pos : 0 ≤ Real.log (1 + u * x) := Real.log_nonneg (by linarith [mul_pos hu hx0])
  have hlog_le : Real.log (1 + u * x) / x ≤ u :=
    (div_le_iff₀ hx0).mpr
      (by linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + u * x)])
  have hden : 1 ≤ (1 + u) / (1 + u * x) := (one_le_div (by positivity)).mpr (by nlinarith)
  rw [norm_div, norm_mul, norm_mul, norm_div, Real.norm_of_nonneg hlog_pos,
    Real.norm_of_nonneg hx0.le, Real.norm_of_nonneg (by positivity : 0 ≤ u * (1 + u)),
    Real.norm_of_nonneg (by positivity : 0 ≤ 1 + u * x)]
  calc ‖(Real.log x) ^ k‖ * Real.log (1 + u * x) / x
      = ‖(Real.log x) ^ k‖ * (Real.log (1 + u * x) / x) := by ring
    _ ≤ ‖(Real.log x) ^ k‖ * u := mul_le_mul_of_nonneg_left hlog_le (norm_nonneg _)
    _ ≤ ‖(Real.log x) ^ k‖ * u * ((1 + u) / (1 + u * x)) :=
        le_mul_of_one_le_right (by positivity) hden
    _ = u * (1 + u) * (‖(Real.log x) ^ k‖ / (1 + u * x)) := by ring

private lemma tendsto_rpow_mul_log_pow_nhdsGT_zero {a : ℝ} (ha : 0 < a) {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun x : ℝ ↦ x ^ a * (Real.log x) ^ k) (𝓝[>] 0) (𝓝 0) := by
  have hbase :=
    (tendsto_log_mul_rpow_nhdsGT_zero (div_pos ha (by positivity : 0 < (k : ℝ)))).pow k
  rw [zero_pow (by omega)] at hbase
  refine hbase.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  rw [mul_pow, ← Real.rpow_natCast (x ^ _), ← Real.rpow_mul hx.le,
    div_mul_cancel₀ _ (by positivity), mul_comm]

private lemma tendsto_log_pow_mul_log_one_add_nhdsGT_zero {u : ℝ} (hu : 0 < u) {k : ℕ}
    (hk : 1 ≤ k) :
    Tendsto (fun x : ℝ ↦ (Real.log x) ^ k * Real.log (1 + u * x)) (𝓝[>] 0) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hlim : Tendsto (fun x : ℝ ↦ u * ‖x ^ (1 : ℝ) * (Real.log x) ^ k‖) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_rpow_mul_log_pow_nhdsGT_zero zero_lt_one hk).norm.const_mul u
  refine squeeze_zero' (eventually_nhdsWithin_of_forall fun _ _ ↦ norm_nonneg _)
    (eventually_nhdsWithin_of_forall fun x (hx : 0 < x) ↦ ?_) hlim
  have hlog_pos : 0 ≤ Real.log (1 + u * x) := Real.log_nonneg (by linarith [mul_pos hu hx])
  have hlog_le : Real.log (1 + u * x) ≤ u * x := by
    linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + u * x)]
  rw [norm_mul, norm_mul, Real.rpow_one, Real.norm_of_nonneg hx.le, Real.norm_of_nonneg hlog_pos]
  calc ‖(Real.log x) ^ k‖ * Real.log (1 + u * x)
      ≤ ‖(Real.log x) ^ k‖ * (u * x) := mul_le_mul_of_nonneg_left hlog_le (norm_nonneg _)
    _ = u * (x * ‖(Real.log x) ^ k‖) := by ring

private lemma integral_mul_log_div_one_add_mul {u : ℝ} (hu : 0 < u) :
    ∫ x in (0 : ℝ)..1, u * Real.log x / (1 + u * x) =
      (TauCeti.Polylog.polylog 2 (-u : ℂ)).re := by
  let f : ℝ → ℝ := fun x ↦ Real.log x * Real.log (1 + u * x)
  let f' : ℝ → ℝ := fun x ↦ Real.log (1 + u * x) / x + u * Real.log x / (1 + u * x)
  have hd : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt f (f' x) x := fun x hx ↦ by
    have hx0 : 0 < x := hx.1
    have hpos : 1 + u * x ≠ 0 := by positivity
    exact ((Real.hasDerivAt_log hx0.ne').mul (hasDerivAt_log_one_add_mul_right hpos)).congr_deriv
      (by dsimp [f']; field_simp [hx0.ne', hpos])
  have hint1 : IntervalIntegrable (fun x : ℝ ↦ Real.log (1 + u * x) / x) volume 0 1 := by
    simpa using intervalIntegrable_log_pow_mul_log_one_add_div hu 0
  have hint2 : IntervalIntegrable (fun x : ℝ ↦ u * Real.log x / (1 + u * x)) volume 0 1 := by
    simpa [mul_div_assoc] using (intervalIntegrable_log_pow_div_one_add_mul hu 1).const_mul u
  have ha : Tendsto f (𝓝[>] 0) (𝓝 0) := by
    simpa [f] using tendsto_log_pow_mul_log_one_add_nhdsGT_zero hu le_rfl
  have hb : Tendsto f (𝓝[<] 1) (𝓝 0) := by
    have hcont : ContinuousAt f 1 := (Real.continuousAt_log one_ne_zero).mul
      ((Real.continuousAt_log (by positivity)).comp (by fun_prop))
    exact (show f 1 = 0 by simp [f]) ▸ hcont.continuousWithinAt.tendsto
  have hibp := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one hd
    (hint1.add hint2) ha hb
  dsimp [f'] at hibp
  rw [intervalIntegral.integral_add hint1 hint2, sub_zero] at hibp
  rw [polylog_two_neg_re hu]; linarith

private lemma integral_mul_log_sq_div_one_add_mul {u : ℝ} (hu : 0 < u) :
    ∫ x in (0 : ℝ)..1, u * (Real.log x) ^ 2 / (1 + u * x) =
      -2 * (TauCeti.Polylog.polylog 3 (-u : ℂ)).re := by
  let f : ℝ → ℝ := fun x ↦ (Real.log x) ^ 2 * Real.log (1 + u * x)
  let f' : ℝ → ℝ := fun x ↦
    2 * (Real.log x * Real.log (1 + u * x) / x) + u * (Real.log x) ^ 2 / (1 + u * x)
  have hd : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt f (f' x) x := fun x hx ↦ by
    have hx0 : 0 < x := hx.1
    have hpos : 1 + u * x ≠ 0 := by positivity
    have hd1 : HasDerivAt (fun t : ℝ ↦ (Real.log t) ^ 2) (2 * Real.log x ^ 1 * x⁻¹) x :=
      (Real.hasDerivAt_log hx0.ne').pow 2
    exact (hd1.mul (hasDerivAt_log_one_add_mul_right hpos)).congr_deriv
      (by dsimp [f']; field_simp [hx0.ne', hpos])
  have hint1 : IntervalIntegrable
      (fun x : ℝ ↦ 2 * (Real.log x * Real.log (1 + u * x) / x)) volume 0 1 := by
    simpa using (intervalIntegrable_log_pow_mul_log_one_add_div hu 1).const_mul 2
  have hint2 :
      IntervalIntegrable (fun x : ℝ ↦ u * (Real.log x) ^ 2 / (1 + u * x)) volume 0 1 := by
    simpa [mul_div_assoc] using (intervalIntegrable_log_pow_div_one_add_mul hu 2).const_mul u
  have ha : Tendsto f (𝓝[>] 0) (𝓝 0) :=
    tendsto_log_pow_mul_log_one_add_nhdsGT_zero hu (by norm_num)
  have hb : Tendsto f (𝓝[<] 1) (𝓝 0) := by
    have hcont : ContinuousAt f 1 := ((Real.continuousAt_log one_ne_zero).pow 2).mul
      ((Real.continuousAt_log (by positivity)).comp (by fun_prop))
    exact (show f 1 = 0 by simp [f]) ▸ hcont.continuousWithinAt.tendsto
  have hibp := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one hd
    (hint1.add hint2) ha hb
  dsimp [f'] at hibp
  rw [intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_const_mul,
    sub_zero] at hibp
  rw [polylog_three_neg_re hu]; linarith

private lemma integral_one_div_one_add_mul_unitInterval {u : ℝ} (hu : 0 < u) :
    ∫ x in (0 : ℝ)..1, 1 / (1 + u * x) = Real.log (1 + u) / u := by
  have hd : ∀ x ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ Real.log (1 + u * s) / u) (1 / (1 + u * x)) x := fun x hx ↦ by
    rw [uIcc_of_le zero_le_one] at hx
    have hx0 : 0 ≤ x := hx.1
    have hpos : 1 + u * x ≠ 0 := by positivity
    exact ((hasDerivAt_log_one_add_mul_right hpos).div_const u).congr_deriv
      (by field_simp [hu.ne', hpos])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (by simpa using intervalIntegrable_log_pow_div_one_add_mul hu 0)]
  simp

private lemma hasDerivAt_polylog_three_neg_re {u₀ : ℝ} (hu₀ : 0 < u₀) :
    HasDerivAt (fun u : ℝ ↦ (TauCeti.Polylog.polylog 3 (-u : ℂ)).re)
      ((TauCeti.Polylog.polylog 2 (-u₀ : ℂ)).re / u₀) u₀ := by
  let μ := volume.restrict (Ioo (0 : ℝ) 1)
  let F : ℝ → ℝ → ℝ := fun u x ↦ Real.log x * Real.log (1 + u * x) / x
  let F' : ℝ → ℝ → ℝ := fun u x ↦ Real.log x / (1 + u * x)
  have hd_int : HasDerivAt (fun u : ℝ ↦ ∫ x, F u x ∂μ)
      ((TauCeti.Polylog.polylog 2 (-u₀ : ℂ)).re / u₀) u₀ := by
    rw [show (TauCeti.Polylog.polylog 2 (-u₀ : ℂ)).re / u₀ = ∫ x, F' u₀ x ∂μ by
      rw [← integral_mul_log_div_one_add_mul hu₀,
        show (fun x : ℝ ↦ u₀ * Real.log x / (1 + u₀ * x)) =
          fun x : ℝ ↦ u₀ * (Real.log x / (1 + u₀ * x)) from funext fun _ ↦ by ring,
        intervalIntegral.integral_const_mul, mul_div_cancel_left₀ _ hu₀.ne',
        intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]]
    have hdom := (integrableOn_real_polygamma_unitInterval (m := 1) le_rfl (z := 1)
      zero_lt_one).norm
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Ioi (0 : ℝ))
      (bound := fun x ↦ ‖x ^ ((1 : ℝ) - 1) * (Real.log x) ^ 1 / (1 - x)‖) (Ioi_mem_nhds hu₀)
      (Eventually.of_forall fun u ↦ (by fun_prop : Measurable (F u)).aestronglyMeasurable)
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
        (by simpa [F] using intervalIntegrable_log_pow_mul_log_one_add_div hu₀ 1))
      (by fun_prop : Measurable (F' u₀)).aestronglyMeasurable ?_ hdom ?_).2
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx u (hu : 0 < u)
      have hx0 : 0 < x := hx.1
      have hx1 : x < 1 := hx.2
      dsimp only [F']
      rw [sub_self, Real.rpow_zero, one_mul, pow_one, norm_div, norm_div,
        Real.norm_of_nonneg (by positivity : 0 ≤ 1 + u * x),
        Real.norm_of_nonneg (sub_pos.mpr hx1).le]
      exact div_le_div_of_nonneg_left (norm_nonneg _) (sub_pos.mpr hx1)
        (by linarith [mul_pos hu hx0])
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx u (hu : 0 < u)
      have hx0 : 0 < x := hx.1
      have hpos : 1 + u * x ≠ 0 := by positivity
      dsimp only [F, F']
      exact (((hasDerivAt_log_one_add_mul_left hpos).const_mul (Real.log x)).div_const
        x).congr_deriv (by field_simp [hx0.ne', hpos])
  refine hd_int.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hu₀] with u hu
  rw [polylog_three_neg_re hu, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo]

private lemma polylog_two_neg_add_inv_re {t : ℝ} (ht : 0 < t) :
    (TauCeti.Polylog.polylog 2 (-t : ℂ)).re +
        (TauCeti.Polylog.polylog 2 ((-(1 / t) : ℝ) : ℂ)).re =
      -(1 / 2) * (Real.log t) ^ 2 - (riemannZeta 2).re := by
  have hz : -(-t : ℂ) ∈ Complex.slitPlane := by
    rw [neg_neg]; exact Complex.ofReal_mem_slitPlane.mpr ht
  have h := congrArg Complex.re (TauCeti.Polylog.polylog_two_add_polylog_two_inv hz)
  rw [neg_neg, ← Complex.ofReal_log ht.le,
    show (-t : ℂ)⁻¹ = ((-(1 / t) : ℝ) : ℂ) by simp [one_div],
    show -(Real.pi ^ 2 / 6 : ℂ) - (1 / 2 : ℂ) * ((Real.log t : ℂ) ^ 2) =
      ((-(Real.pi ^ 2 / 6) - 1 / 2 * (Real.log t) ^ 2 : ℝ) : ℂ) by push_cast; ring,
    Complex.add_re, Complex.ofReal_re, ← Harmonic.riemannZeta_two_re] at h
  linarith

private lemma polylog_three_neg_sub_inv_re {t : ℝ} (ht : 0 < t) :
    (TauCeti.Polylog.polylog 3 (-t : ℂ)).re -
        (TauCeti.Polylog.polylog 3 ((-(1 / t) : ℝ) : ℂ)).re =
      -(1 / 6) * (Real.log t) ^ 3 - (riemannZeta 2).re * Real.log t := by
  let g : ℝ → ℝ := fun s ↦
    (TauCeti.Polylog.polylog 3 (-s : ℂ)).re -
      (TauCeti.Polylog.polylog 3 ((-(1 / s) : ℝ) : ℂ)).re +
      (1 / 6) * (Real.log s) ^ 3 + (riemannZeta 2).re * Real.log s
  have hd : ∀ s ∈ Ioi (0 : ℝ), HasDerivAt g 0 s := fun s (hs : 0 < s) ↦ by
    have hd1 := hasDerivAt_polylog_three_neg_re hs
    have hinv : HasDerivAt (fun u : ℝ ↦ 1 / u) (-(1 / s ^ 2)) s := by
      simpa [one_div] using hasDerivAt_inv hs.ne'
    have hd2 : HasDerivAt (fun u : ℝ ↦ (TauCeti.Polylog.polylog 3 ((-(1 / u) : ℝ) : ℂ)).re)
        (((TauCeti.Polylog.polylog 2 ((-(1 / s) : ℝ) : ℂ)).re / (1 / s)) * (-(1 / s ^ 2))) s := by
      simpa [Function.comp_def] using
        (hasDerivAt_polylog_three_neg_re (one_div_pos.mpr hs)).comp s hinv
    have hd3 : HasDerivAt (fun u : ℝ ↦ (1 / 6) * (Real.log u) ^ 3)
        ((1 / 2) * (Real.log s) ^ 2 / s) s :=
      (((Real.hasDerivAt_log hs.ne').pow 3).const_mul (1 / 6 : ℝ)).congr_deriv
        (by field_simp [hs.ne']; ring)
    have hd4 : HasDerivAt (fun u : ℝ ↦ (riemannZeta 2).re * Real.log u)
        ((riemannZeta 2).re / s) s :=
      ((Real.hasDerivAt_log hs.ne').const_mul (riemannZeta 2).re).congr_deriv (by ring)
    refine (((hd1.sub hd2).add hd3).add hd4).congr_deriv ?_
    have hrew := polylog_two_neg_add_inv_re hs
    field_simp [hs.ne']; linarith
  have hconst := IsOpen.is_const_of_deriv_eq_zero isOpen_Ioi isPreconnected_Ioi
    (fun s hs ↦ (hd s hs).differentiableAt.differentiableWithinAt)
    (fun s hs ↦ (hd s hs).deriv) ht (zero_lt_one : (1 : ℝ) ∈ Ioi 0)
  have hg1 : g 1 = 0 := by dsimp [g]; simp
  rw [hg1] at hconst; dsimp [g] at hconst; linarith

private lemma partial_fraction_unit {t x : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (hx0 : 0 ≤ x)
    (w : ℝ) :
    w / ((t + x) * (1 + t * x)) =
      (1 / (1 - t ^ 2)) * ((1 / t) * w / (1 + (1 / t) * x) - t * w / (1 + t * x)) := by
  have h1mt2 : 1 - t ^ 2 ≠ 0 := (by nlinarith : 0 < 1 - t ^ 2).ne'
  have htx : t + x ≠ 0 := (by linarith : 0 < t + x).ne'
  have h1tx : 1 + t * x ≠ 0 := (by positivity : 0 < 1 + t * x).ne'
  have h1dx : 1 + 1 / t * x ≠ 0 := (by positivity : 0 < 1 + 1 / t * x).ne'
  field_simp [ht0.ne', h1mt2, htx, h1tx, h1dx]; ring

private lemma inner_integral_closed_form {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    ∫ x in Ioi (0 : ℝ), (Real.log x) ^ 3 / ((1 + x) * (1 + t ^ 2 * x)) =
      4 * (Real.log t) ^ 4 / (1 - t ^ 2) +
        12 * (riemannZeta 2).re * (Real.log t) ^ 2 / (1 - t ^ 2) := by
  have h1mt2_ne : 1 - t ^ 2 ≠ 0 := (by nlinarith : 0 < 1 - t ^ 2).ne'
  have hint_rat : ∫ x in (0 : ℝ)..1, 1 / ((t + x) * (1 + t * x)) =
      -Real.log t / (1 - t ^ 2) := by
    have hp1 : IntervalIntegrable (fun x : ℝ ↦ (1 / t) * (1 / (1 + (1 / t) * x))) volume 0 1 := by
      simpa using (intervalIntegrable_log_pow_div_one_add_mul (one_div_pos.mpr ht0) 0).const_mul
        (1 / t)
    have hp2 : IntervalIntegrable (fun x : ℝ ↦ t * (1 / (1 + t * x))) volume 0 1 := by
      simpa using (intervalIntegrable_log_pow_div_one_add_mul ht0 0).const_mul t
    have hpf : ∫ x in (0 : ℝ)..1, 1 / ((t + x) * (1 + t * x)) =
        (1 / (1 - t ^ 2)) * ∫ x in (0 : ℝ)..1,
          ((1 / t) * (1 / (1 + (1 / t) * x)) - t * (1 / (1 + t * x))) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [uIcc_of_le zero_le_one] at hx
      rw [partial_fraction_unit ht0 ht1 hx.1 1]; ring
    rw [hpf, intervalIntegral.integral_sub hp1 hp2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_one_div_one_add_mul_unitInterval (one_div_pos.mpr ht0),
      integral_one_div_one_add_mul_unitInterval ht0,
      show 1 + 1 / t = (1 + t) / t by field_simp [ht0.ne']; ring,
      Real.log_div (by positivity) ht0.ne']
    field_simp [ht0.ne', h1mt2_ne]; ring
  have hint_log2 : ∫ x in (0 : ℝ)..1, (Real.log x) ^ 2 / ((t + x) * (1 + t * x)) =
      2 / (1 - t ^ 2) *
        ((TauCeti.Polylog.polylog 3 (-t : ℂ)).re -
          (TauCeti.Polylog.polylog 3 ((-(1 / t) : ℝ) : ℂ)).re) := by
    have hp1 : IntervalIntegrable
        (fun x : ℝ ↦ (1 / t) * (Real.log x) ^ 2 / (1 + (1 / t) * x)) volume 0 1 := by
      simpa [mul_div_assoc] using
        (intervalIntegrable_log_pow_div_one_add_mul (one_div_pos.mpr ht0) 2).const_mul (1 / t)
    have hp2 : IntervalIntegrable
        (fun x : ℝ ↦ t * (Real.log x) ^ 2 / (1 + t * x)) volume 0 1 := by
      simpa [mul_div_assoc] using
        (intervalIntegrable_log_pow_div_one_add_mul ht0 2).const_mul t
    have hpf : ∫ x in (0 : ℝ)..1, (Real.log x) ^ 2 / ((t + x) * (1 + t * x)) =
        (1 / (1 - t ^ 2)) * ∫ x in (0 : ℝ)..1,
          ((1 / t) * (Real.log x) ^ 2 / (1 + (1 / t) * x) -
            t * (Real.log x) ^ 2 / (1 + t * x)) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [uIcc_of_le zero_le_one] at hx
      exact partial_fraction_unit ht0 ht1 hx.1 ((Real.log x) ^ 2)
    have hev1 := integral_mul_log_sq_div_one_add_mul (one_div_pos.mpr ht0)
    rw [show (-(1 / t : ℝ) : ℂ) = ((-(1 / t) : ℝ) : ℂ) by push_cast; ring] at hev1
    rw [hpf, intervalIntegral.integral_sub hp1 hp2, hev1, integral_mul_log_sq_div_one_add_mul ht0]
    ring
  rw [inner_integral_split_unit ht0, hint_log2, polylog_three_neg_sub_inv_re ht0, hint_rat]
  field_simp [h1mt2_ne]; ring

private lemma intervalIntegrable_pow_mul_log_pow_unitInterval (j n : ℕ) :
    IntervalIntegrable (fun t : ℝ ↦ t ^ j * (Real.log t) ^ n) volume 0 1 := by
  have h1 := (intervalIntegrable_log_pow_div_one_add_mul zero_lt_one n).const_mul 2
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at h1 ⊢
  refine h1.norm.mono' (by fun_prop : Measurable _).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have ht0 : 0 < t := ht.1
  have ht1 : t < 1 := ht.2
  rw [one_mul, norm_mul, norm_mul, norm_div, Real.norm_of_nonneg (pow_nonneg ht0.le j),
    Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2),
    Real.norm_of_nonneg (by linarith : 0 ≤ 1 + t)]
  have hpow : t ^ j ≤ 1 := pow_le_one₀ ht0.le ht1.le
  have hden : 1 ≤ 2 / (1 + t) := (one_le_div (by linarith)).mpr (by linarith)
  calc t ^ j * ‖(Real.log t) ^ n‖
      ≤ 1 * ‖(Real.log t) ^ n‖ := mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
    _ ≤ 1 * ‖(Real.log t) ^ n‖ * (2 / (1 + t)) := le_mul_of_one_le_right (by positivity) hden
    _ = 2 * (‖(Real.log t) ^ n‖ / (1 + t)) := by ring

private lemma integral_pow_mul_log_pow_unitInterval (j n : ℕ) :
    ∫ t in (0 : ℝ)..1, t ^ j * (Real.log t) ^ n =
      (-1 : ℝ) ^ n * (n.factorial : ℝ) / ((j : ℝ) + 1) ^ (n + 1) := by
  have hj1 : (j : ℝ) + 1 ≠ 0 := by positivity
  induction n with
  | zero =>
    simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, zero_add]
    have hd : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ s ^ (j + 1) / ((j : ℝ) + 1)) (t ^ j) t := fun t _ ↦
      ((hasDerivAt_pow (j + 1) t).div_const ((j : ℝ) + 1)).congr_deriv
        (by simp only [Nat.add_sub_cancel]; push_cast; field_simp [hj1])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (Continuous.intervalIntegrable (by fun_prop) 0 1)]
    simp [zero_pow (Nat.succ_ne_zero j)]
  | succ n ih =>
    let f : ℝ → ℝ := fun t ↦ t ^ (j + 1) / ((j : ℝ) + 1) * (Real.log t) ^ (n + 1)
    let f' : ℝ → ℝ := fun t ↦
      t ^ j * (Real.log t) ^ (n + 1) +
        (((n : ℝ) + 1) / ((j : ℝ) + 1)) * (t ^ j * (Real.log t) ^ n)
    have hd : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt f (f' t) t := fun t ht ↦ by
      have ht0 : 0 < t := ht.1
      have hd1 : HasDerivAt (fun s : ℝ ↦ s ^ (j + 1) / ((j : ℝ) + 1)) (t ^ j) t :=
        ((hasDerivAt_pow (j + 1) t).div_const ((j : ℝ) + 1)).congr_deriv
          (by simp only [Nat.add_sub_cancel]; push_cast; field_simp [hj1])
      exact (hd1.mul ((Real.hasDerivAt_log ht0.ne').pow (n + 1))).congr_deriv
        (by dsimp [f']; rw [pow_succ t j]; push_cast; field_simp [ht0.ne', hj1])
    have hint1 := intervalIntegrable_pow_mul_log_pow_unitInterval j (n + 1)
    have hint2 := (intervalIntegrable_pow_mul_log_pow_unitInterval j n).const_mul
      (((n : ℝ) + 1) / ((j : ℝ) + 1))
    have ha : Tendsto f (𝓝[>] 0) (𝓝 0) := by
      have hlim := (tendsto_rpow_mul_log_pow_nhdsGT_zero (a := (j : ℝ) + 1) (by positivity)
        (k := n + 1) (by omega)).const_mul (1 / ((j : ℝ) + 1))
      rw [mul_zero] at hlim
      refine hlim.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (_ : 0 < t)
      dsimp [f]
      rw [show (j : ℝ) + 1 = ((j + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
      push_cast; ring
    have hb : Tendsto f (𝓝[<] 1) (𝓝 0) := by
      have hcont : ContinuousAt f 1 :=
        (ContinuousAt.div (by fun_prop) continuousAt_const hj1).mul
          ((Real.continuousAt_log one_ne_zero).pow (n + 1))
      exact (show f 1 = 0 by simp [f, zero_pow (Nat.succ_ne_zero n)]) ▸
        hcont.continuousWithinAt.tendsto
    have hibp := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one hd
      (hint1.add hint2) ha hb
    dsimp [f'] at hibp
    rw [intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_const_mul,
      ih, sub_zero] at hibp
    have hstep : ∫ t in (0 : ℝ)..1, t ^ j * (Real.log t) ^ (n + 1) =
        -((((n : ℝ) + 1) / ((j : ℝ) + 1)) *
          ((-1 : ℝ) ^ n * (n.factorial : ℝ) / ((j : ℝ) + 1) ^ (n + 1))) := by linarith
    rw [hstep, Nat.factorial_succ, pow_succ (-1 : ℝ) n, pow_succ ((j : ℝ) + 1) (n + 1)]
    push_cast; field_simp [hj1]

private lemma integrableOn_log_even_pow_div_one_sub_sq {m : ℕ} (hm : 1 ≤ m) :
    IntegrableOn (fun t : ℝ ↦ (Real.log t) ^ (2 * m) / (1 - t ^ 2)) (Ioo (0 : ℝ) 1) := by
  refine (integrableOn_real_polygamma_unitInterval (m := 2 * m) (by omega)
    (z := 1) zero_lt_one).norm.mono' (by fun_prop : Measurable _).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have ht0 : 0 < t := ht.1
  have ht1 : t < 1 := ht.2
  rw [sub_self, Real.rpow_zero, one_mul, norm_div, norm_div,
    Real.norm_of_nonneg (by nlinarith : 0 ≤ 1 - t ^ 2),
    Real.norm_of_nonneg (sub_pos.mpr ht1).le]
  exact div_le_div_of_nonneg_left (norm_nonneg _) (sub_pos.mpr ht1) (by nlinarith)

private lemma integral_log_even_pow_div_one_sub_sq {m : ℕ} (hm : 1 ≤ m) :
    ∫ t in (0 : ℝ)..1, (Real.log t) ^ (2 * m) / (1 - t ^ 2) =
      ((2 * m).factorial : ℝ) * (1 - 1 / (2 : ℝ) ^ (2 * m + 1)) *
        (riemannZeta ((2 * m + 1 : ℕ) : ℂ)).re := by
  let F : ℕ → ℝ → ℝ := fun j t ↦ t ^ (2 * j) * (Real.log t) ^ (2 * m)
  have hF_int : ∀ j : ℕ, IntegrableOn (F j) (Ioo (0 : ℝ) 1) := fun j ↦
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
      (intervalIntegrable_pow_mul_log_pow_unitInterval (2 * j) (2 * m))
  have hF_eval : ∀ j : ℕ, ∫ t in Ioo (0 : ℝ) 1, F j t =
      ((2 * m).factorial : ℝ) / (2 * (j : ℝ) + 1) ^ (2 * m + 1) := fun j ↦ by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    dsimp [F]
    rw [integral_pow_mul_log_pow_unitInterval (2 * j) (2 * m),
      Even.neg_one_pow ⟨m, by omega⟩, one_mul]
    push_cast; rfl
  have hF_norm : ∀ j : ℕ, ∫ t in Ioo (0 : ℝ) 1, ‖F j t‖ =
      ((2 * m).factorial : ℝ) / (2 * (j : ℝ) + 1) ^ (2 * m + 1) := fun j ↦ by
    rw [← hF_eval j]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have hnn : 0 ≤ (Real.log t) ^ (2 * m) := by
      rw [pow_mul]; exact pow_nonneg (sq_nonneg _) m
    exact Real.norm_of_nonneg (mul_nonneg (pow_nonneg ht.1.le _) hnn)
  have hsum_norm : Summable (fun j : ℕ ↦ ∫ t in Ioo (0 : ℝ) 1, ‖F j t‖) := by
    simp_rw [hF_norm]
    exact ((Harmonic.summable_one_div_two_mul_add_one_pow (by omega : 2 ≤ 2 * m + 1)).mul_left
      ((2 * m).factorial : ℝ)).congr fun _ ↦ by ring
  have hcongr : ∫ t in (0 : ℝ)..1, (Real.log t) ^ (2 * m) / (1 - t ^ 2) =
      ∫ t in Ioo (0 : ℝ) 1, ∑' j : ℕ, F j t := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have hgeom := (hasSum_geometric_of_lt_one (sq_nonneg t)
      (by nlinarith [ht.1, ht.2] : t ^ 2 < 1)).tsum_eq
    dsimp [F]; simp_rw [pow_mul]; rw [tsum_mul_right, hgeom]; ring
  have hswap : ∫ t in Ioo (0 : ℝ) 1, ∑' j : ℕ, F j t = ∑' j : ℕ, ∫ t in Ioo (0 : ℝ) 1, F j t :=
    integral_tsum (fun j ↦ (hF_int j).aestronglyMeasurable) (by
      have hterm : (fun j : ℕ ↦ ∫⁻ t in Ioo (0 : ℝ) 1, ‖F j t‖ₑ) =
          fun j : ℕ ↦ ENNReal.ofReal (∫ t in Ioo (0 : ℝ) 1, ‖F j t‖) := by
        ext j; exact (ofReal_integral_norm_eq_lintegral_eNorm (hF_int j)).symm
      rw [hterm, ← ENNReal.ofReal_tsum_of_nonneg
        (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hsum_norm]
      exact ENNReal.ofReal_ne_top)
  rw [hcongr, hswap]; simp_rw [hF_eval]
  rw [show (∑' j : ℕ, ((2 * m).factorial : ℝ) / (2 * (j : ℝ) + 1) ^ (2 * m + 1)) =
      ((2 * m).factorial : ℝ) * ∑' j : ℕ, 1 / (2 * (j : ℝ) + 1) ^ (2 * m + 1) by
    rw [← tsum_mul_left]; exact tsum_congr fun _ ↦ by ring,
    Harmonic.tsum_one_div_two_mul_add_one_pow (by omega : 2 ≤ 2 * m + 1)]
  ring

/-- Closed-form evaluation of $\int_0^{\pi/2} x\ln^3(\tan x)\,dx$:
$$\int_0^{\pi/2} x\ln^3(\tan x)\,dx
  = \frac{93}{16}\zeta(5) + \frac{21}{16}\zeta(2)\zeta(3).$$ -/
theorem lemma5_iii :
    ∫ x in (0 : ℝ)..(Real.pi / 2), x * (Real.log (Real.tan x)) ^ 3 =
      93 / 16 * (riemannZeta 5).re + 21 / 16 * (riemannZeta 2).re * (riemannZeta 3).re := by
  rw [eq_2_1]
  have houter : ∫ t in (0 : ℝ)..1,
        (∫ x in Ioi (0 : ℝ), (Real.log x) ^ 3 / ((1 + x) * (1 + t ^ 2 * x))) =
      4 * (∫ t in (0 : ℝ)..1, (Real.log t) ^ 4 / (1 - t ^ 2)) +
        12 * (riemannZeta 2).re * (∫ t in (0 : ℝ)..1, (Real.log t) ^ 2 / (1 - t ^ 2)) := by
    have hi4 := integrableOn_log_even_pow_div_one_sub_sq (m := 2) (by norm_num)
    have hi2 := integrableOn_log_even_pow_div_one_sub_sq (m := 1) le_rfl
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    have hcongr : ∫ t in Ioo (0 : ℝ) 1,
          (∫ x in Ioi (0 : ℝ), (Real.log x) ^ 3 / ((1 + x) * (1 + t ^ 2 * x))) =
        ∫ t in Ioo (0 : ℝ) 1,
          (4 * ((Real.log t) ^ (2 * 2) / (1 - t ^ 2)) +
            (12 * (riemannZeta 2).re) * ((Real.log t) ^ (2 * 1) / (1 - t ^ 2))) := by
      refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
      rw [inner_integral_closed_form ht.1 ht.2]; norm_num; ring
    rw [hcongr, integral_add (hi4.const_mul 4) (hi2.const_mul (12 * (riemannZeta 2).re)),
      integral_const_mul, integral_const_mul,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  have hv4 := integral_log_even_pow_div_one_sub_sq (m := 2) (by norm_num)
  have hv2 := integral_log_even_pow_div_one_sub_sq (m := 1) le_rfl
  norm_num [Nat.factorial] at hv4 hv2
  rw [houter, hv4, hv2]; ring

end Papers.arxiv_2510_15008
