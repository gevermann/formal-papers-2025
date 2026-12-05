module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sabrina Mulinacci, Massimo Ricci, "Kaminsky
   Type Functional Equations and Bivariate Residual Lifetimes Distributions", arXiv:2508.05079,
   https://arxiv.org/abs/2508.05079. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2508_05079.MixingFamilies
public import «Papers».arxiv_2508_05079.SingularityAndCopulas

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Kendall Distribution Functions and Example 5.1 (Section 5.1)

This module formalizes Section 5.1 (`\label{PWB_Kendall}`, lines 491–520) and Example 5.1
(`\label{Example6}`, lines 522–552) of Mulinacci and Ricci (2025), *Kaminsky Type Functional
Equations and Bivariate Residual Lifetimes Distributions* (`arXiv:2508.05079`):

* **Kendall's distribution function (`\label{PWB_Kendall}`, `\label{Kendall_equation}`,
  lines 493–520)**: comonotonicity and independence benchmarks
  (`kendallFun_frechetUpper_benchmark`, `kendallFun_indep_benchmark`), Kendall's tau recovery
  (`copula_kendallTau_integral`), Fisher-type marginal integral `fisherInfoIntegral`, Ricci's
  formula `ricciKendallFun`, and time-dependent `timeDependentKendallFun` with its `t = 0` and
  shifted forms.
* **Example 5.1 (`\label{Example6}`, lines 522–552)**: closed-form Fisher integrals `J_i(x)`
  (`fisherInfoIntegral_mulinacciMarginal`, `mulinacci_ricciBracket_eq`), the equal-parameter
  diagonal identity `mulinacciWeakLmp_same_diag`, both the printed and sharp repaired
  time-dependent Kendall functions `K_t(s)` for all four mixing families (Gamma, Stable, Sibuya,
  and Logarithmic series), and explicit counterexamples (`example6_gammaMix_printed_ne_repaired`,
  `example6_stableMix_printed_ne_repaired`, `example6_sibuyaMix_printed_ne_repaired`,
  `example6_logSeriesMix_printed_ne_repaired`) separating the printed and repaired formulas.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology

namespace Papers.arxiv_2508_05079

/-! ### 1. Kendall's Distribution Function and Ricci's Formula (`\label{Kendall_equation}`) -/

/-- Comonotonicity benchmark (line 496): `K(t) = t` on `[0, 1]` and `τ = 1`. -/
theorem kendallFun_frechetUpper_benchmark {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Copula.frechetUpper.kendallFun t = t ∧ kendallTau Copula.frechetUpper.measure = 1 :=
  ⟨Copula.kendallFun_frechetUpper ht, Copula.kendallTau_measure_frechetUpper_eq_one.1⟩

/-- Independence benchmark (line 496): `K(t) = t - t log t` on `(0, 1]` and `τ = 0`. -/
theorem kendallFun_indep_benchmark {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
    Copula.indep.kendallFun t = t - t * Real.log t ∧ kendallTau Copula.indep.measure = 0 :=
  ⟨Copula.kendallFun_indep ht, Copula.kendallTau_measure_indep_eq_zero.1⟩

/-- Recovery of Kendall's `τ` from `C.kendallFun` (line 498):
`\tau = 3 - 4 \int_0^1 K(t)\, dt`. -/
theorem copula_kendallTau_integral (C : Copula) :
    kendallTau C.measure = 3 - 4 * ∫ t in (0 : ℝ)..1, C.kendallFun t :=
  Copula.kendallTau_measure_eq_three_sub_four_mul_integral_kendallFun C

/-- Marginal Fisher-type integral
`J_i(v) = \int_0^{\bar G_i^{-1}(v)} (g_i(z)^2 / \bar G_i(z)^2) dz`
(`\label{Kendall_equation}`, line 508). -/
def fisherInfoIntegral (G_i g_i invG_i : ℝ → ℝ) (v : ℝ) : ℝ :=
  ∫ z in (0 : ℝ)..(invG_i v), g_i z ^ 2 / G_i z ^ 2

/-- Definitional unfolding of `fisherInfoIntegral`. -/
theorem fisherInfoIntegral_def (G_i g_i invG_i : ℝ → ℝ) (v : ℝ) :
    fisherInfoIntegral G_i g_i invG_i v =
      ∫ z in (0 : ℝ)..(invG_i v), g_i z ^ 2 / G_i z ^ 2 := (rfl)

/-- Ricci's auxiliary function `H(v) = h'(v) v [2 \ln(v) + \lambda^{-1}(J_1(v) + J_2(v))]`
(line 507). -/
def ricciHFun (h' : ℝ → ℝ) (lam : ℝ) (J₁ J₂ : ℝ → ℝ) (v : ℝ) : ℝ :=
  h' v * v * (2 * Real.log v + (1 / lam) * (J₁ v + J₂ v))

/-- Definitional unfolding of `ricciHFun`. -/
theorem ricciHFun_def (h' : ℝ → ℝ) (lam : ℝ) (J₁ J₂ : ℝ → ℝ) (v : ℝ) :
    ricciHFun h' lam J₁ J₂ v = h' v * v * (2 * Real.log v + (1 / lam) * (J₁ v + J₂ v)) := (rfl)

/-- Ricci (2024) Kendall distribution formula `K(s) = s - H(h^{-1}(s))`
(`\label{Kendall_equation}`, line 502). -/
def ricciKendallFun (hInv h' : ℝ → ℝ) (lam : ℝ) (J₁ J₂ : ℝ → ℝ) (s : ℝ) : ℝ :=
  s - ricciHFun h' lam J₁ J₂ (hInv s)

/-- Definitional unfolding of `ricciKendallFun`. -/
theorem ricciKendallFun_def (hInv h' : ℝ → ℝ) (lam : ℝ) (J₁ J₂ : ℝ → ℝ) (s : ℝ) :
    ricciKendallFun hInv h' lam J₁ J₂ s = s - ricciHFun h' lam J₁ J₂ (hInv s) := (rfl)

/-- Time-dependent Kendall distribution function `K_t(s) = s - H_{h_t}(h_t^{-1}(s))`
(lines 513–518). -/
def timeDependentKendallFun (h hInv h' : ℝ → ℝ) (lam : ℝ) (J₁ J₂ : ℝ → ℝ) (t s : ℝ) : ℝ :=
  s - ricciHFun (fun v ↦ Real.exp (-t) * h' (Real.exp (-t) * v) / h (Real.exp (-t)))
    lam J₁ J₂ (hInv (s * h (Real.exp (-t))) / Real.exp (-t))

/-- Definitional unfolding of `timeDependentKendallFun`. -/
theorem timeDependentKendallFun_def (h hInv h' : ℝ → ℝ) (lam : ℝ) (J₁ J₂ : ℝ → ℝ) (t s : ℝ) :
    timeDependentKendallFun h hInv h' lam J₁ J₂ t s =
      s - ricciHFun (fun v ↦ Real.exp (-t) * h' (Real.exp (-t) * v) / h (Real.exp (-t)))
        lam J₁ J₂ (hInv (s * h (Real.exp (-t))) / Real.exp (-t)) := (rfl)

/-- At `t = 0`, `timeDependentKendallFun` reduces to `ricciKendallFun` whenever `h 1 = 1`. -/
@[simp]
theorem timeDependentKendallFun_zero {h : ℝ → ℝ} (hh1 : h 1 = 1) (hInv h' : ℝ → ℝ)
    (lam : ℝ) (J₁ J₂ : ℝ → ℝ) (s : ℝ) :
    timeDependentKendallFun h hInv h' lam J₁ J₂ 0 s = ricciKendallFun hInv h' lam J₁ J₂ s := by
  simp [timeDependentKendallFun_def, ricciKendallFun_def, ricciHFun_def, hh1]

/-- Shifted form of `timeDependentKendallFun` in terms of `w = h^{-1}(s h(e^{-t})) > 0`. -/
theorem timeDependentKendallFun_eq_shifted (h hInv h' : ℝ → ℝ) (lam : ℝ) (J₁ J₂ : ℝ → ℝ)
    (t s : ℝ) {w : ℝ} (hw : w = hInv (s * h (Real.exp (-t)))) (hw_pos : 0 < w) :
    timeDependentKendallFun h hInv h' lam J₁ J₂ t s =
      s - (h' w * w / h (Real.exp (-t))) *
        (2 * (t + Real.log w) +
          (1 / lam) * (J₁ (w / Real.exp (-t)) + J₂ (w / Real.exp (-t)))) := by
  have hexp_ne : Real.exp (-t) ≠ 0 := (Real.exp_pos _).ne'
  rw [timeDependentKendallFun_def, ricciHFun_def, ← hw, mul_div_cancel₀ _ hexp_ne,
    Real.log_div hw_pos.ne' hexp_ne, Real.log_exp]
  congr 1
  have h1 : Real.exp (-t) * h' w / h (Real.exp (-t)) * (w / Real.exp (-t)) =
      h' w * w / h (Real.exp (-t)) := by field_simp [hexp_ne]
  rw [h1]; congr 1; ring

/-! ### 2. Example 5.1 (`\label{Example6}`, lines 522–552) -/

/-- Inverse marginal survival function `\bar G_{\alpha,\gamma,\alpha_i,i}^{-1}(x)` for
`x ∈ (0, 1]`. -/
def mulinacciMarginalInv (α γ α_i x : ℝ) : ℝ :=
  (1 / γ) * Real.log ((x ^ (-α) - α_i) / (1 - α_i))

/-- Right-inverse property `mulinacciMarginal α γ α_i (mulinacciMarginalInv α γ α_i x) = x`. -/
theorem mulinacciMarginal_mulinacciMarginalInv {α γ α_i x : ℝ} (hα : 0 < α) (hγ : γ ≠ 0)
    (h1 : α_i < 1) (hx0 : 0 < x) (hx1 : x ≤ 1) :
    mulinacciMarginal α γ α_i (mulinacciMarginalInv α γ α_i x) = x := by
  have h1α : 0 < 1 - α_i := by linarith
  have hx_negα : 1 ≤ x ^ (-α) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hx0 hx1 (neg_nonpos.mpr hα.le)
  rw [mulinacciMarginal_def, mulinacciMarginalInv,
    show γ * ((1 / γ) * Real.log ((x ^ (-α) - α_i) / (1 - α_i))) =
      Real.log ((x ^ (-α) - α_i) / (1 - α_i)) by field_simp [hγ],
    Real.exp_log (div_pos (by linarith) h1α), mul_div_cancel₀ _ h1α.ne', add_sub_cancel,
    ← Real.rpow_mul hx0.le, show (-α) * (-1 / α) = 1 by field_simp [hα.ne'], Real.rpow_one]

/-- Closed-form Fisher integral
`J_i(x) = (\gamma / \alpha^2)(\alpha_i x^\alpha - \alpha \ln x - \alpha_i)` (line 525). -/
def mulinacciFisherClosed (α γ α_i x : ℝ) : ℝ :=
  (γ / α ^ 2) * (α_i * x ^ α - α * Real.log x - α_i)

/-- Definitional unfolding of `mulinacciFisherClosed`. -/
theorem mulinacciFisherClosed_def (α γ α_i x : ℝ) :
    mulinacciFisherClosed α γ α_i x =
      (γ / α ^ 2) * (α_i * x ^ α - α * Real.log x - α_i) := (rfl)

/-- **Example 5.1 integral identity** (line 525): exact FTC proof of `J_i(x)` on `(0, 1]`. -/
theorem fisherInfoIntegral_mulinacciMarginal {α γ α_i x : ℝ} (hα : 0 < α) (hγ : 0 < γ)
    (h0 : 0 < α_i) (h1 : α_i < 1) (hx0 : 0 < x) (hx1 : x ≤ 1) :
    fisherInfoIntegral (mulinacciMarginal α γ α_i)
      (fun z ↦ -deriv (mulinacciMarginal α γ α_i) z)
      (mulinacciMarginalInv α γ α_i) x =
      mulinacciFisherClosed α γ α_i x := by
  have h1α : 0 < 1 - α_i := by linarith
  have hx_negα : 1 ≤ x ^ (-α) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hx0 hx1 (neg_nonpos.mpr hα.le)
  let u : ℝ → ℝ := fun z ↦ α_i + (1 - α_i) * Real.exp (γ * z)
  let F : ℝ → ℝ := fun z ↦ (γ / α ^ 2) * (Real.log (u z) + α_i / u z)
  have hu_pos : ∀ z : ℝ, 0 < u z := fun z ↦ by
    dsimp only [u]; have := mul_pos h1α (Real.exp_pos (γ * z)); linarith
  have hu_deriv : ∀ z : ℝ, HasDerivAt u ((1 - α_i) * (Real.exp (γ * z) * γ)) z := by
    intro z
    exact ((((hasDerivAt_id z).const_mul γ).exp).const_mul (1 - α_i)).const_add α_i
      |>.congr_deriv (by simp)
      |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ by dsimp only [u]; rfl)
  have hF_deriv : ∀ z ∈ Set.uIcc 0 (mulinacciMarginalInv α γ α_i x),
      HasDerivAt F ((-deriv (mulinacciMarginal α γ α_i) z) ^ 2 /
        mulinacciMarginal α γ α_i z ^ 2) z := by
    intro z _
    have hlog_d : HasDerivAt (fun w ↦ Real.log (u w))
        (((1 - α_i) * (Real.exp (γ * z) * γ)) / u z) z := (hu_deriv z).log (hu_pos z).ne'
    have hinv_d : HasDerivAt (fun w ↦ α_i / u w)
        (-α_i * ((1 - α_i) * (Real.exp (γ * z) * γ)) / u z ^ 2) z := by
      simpa [div_eq_mul_inv, mul_assoc] using ((hu_deriv z).inv (hu_pos z).ne').const_mul α_i
    convert (hlog_d.add hinv_d).const_mul (γ / α ^ 2) using 1
    rw [(hasDerivAt_mulinacciMarginal hα.ne' h0 h1 z).deriv, mulinacciHazardRate_def]
    have hS_ne : mulinacciMarginal α γ α_i z ≠ 0 := (mulinacciMarginal_pos α γ h0 h1 z).ne'
    change _ = (γ / α ^ 2) * (((1 - α_i) * (Real.exp (γ * z) * γ)) / u z +
      -α_i * ((1 - α_i) * (Real.exp (γ * z) * γ)) / u z ^ 2)
    field_simp [hα.ne', (hu_pos z).ne', hS_ne]; ring
  have hint_eq : ∀ z : ℝ, (-deriv (mulinacciMarginal α γ α_i) z) ^ 2 /
      mulinacciMarginal α γ α_i z ^ 2 = mulinacciHazardRate α γ α_i z ^ 2 := by
    intro z; rw [(hasDerivAt_mulinacciMarginal hα.ne' h0 h1 z).deriv]
    have hS_ne : mulinacciMarginal α γ α_i z ≠ 0 := (mulinacciMarginal_pos α γ h0 h1 z).ne'
    field_simp [hS_ne]
  have hint : IntervalIntegrable (fun z ↦ (-deriv (mulinacciMarginal α γ α_i) z) ^ 2 /
      mulinacciMarginal α γ α_i z ^ 2) volume 0 (mulinacciMarginalInv α γ α_i x) := by
    simp_rw [hint_eq, mulinacciHazardRate_def]
    exact (Continuous.pow (continuous_const.mul
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).div
        (continuous_const.add (continuous_const.mul
          (Real.continuous_exp.comp (continuous_const.mul continuous_id))))
        fun z ↦ (hu_pos z).ne')) 2).intervalIntegrable _ _
  rw [fisherInfoIntegral_def, intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hint]
  have hu0 : u 0 = 1 := by simp [u]
  have hu_inv : u (mulinacciMarginalInv α γ α_i x) = x ^ (-α) := by
    dsimp only [u, mulinacciMarginalInv]
    rw [show γ * ((1 / γ) * Real.log ((x ^ (-α) - α_i) / (1 - α_i))) =
      Real.log ((x ^ (-α) - α_i) / (1 - α_i)) by field_simp [hγ.ne'],
      Real.exp_log (div_pos (by linarith) h1α), mul_div_cancel₀ _ h1α.ne', add_sub_cancel]
  dsimp only [F]
  rw [hu_inv, hu0, Real.log_one, div_one, zero_add, Real.log_rpow hx0,
    div_eq_mul_inv α_i (x ^ (-α)), ← Real.rpow_neg hx0.le, neg_neg, mulinacciFisherClosed]
  ring

/-- Cancellation identity `2 \ln v + (\alpha / \gamma)(J_1(v) + J_2(v)) =
((\alpha_1 + \alpha_2) / \alpha)(v^\alpha - 1)` for Example 5.1. -/
theorem mulinacci_ricciBracket_eq {α γ α₁ α₂ v : ℝ} (hα : α ≠ 0) (hγ : γ ≠ 0) :
    2 * Real.log v + (1 / (γ / α)) *
      (mulinacciFisherClosed α γ α₁ v + mulinacciFisherClosed α γ α₂ v) =
      ((α₁ + α₂) / α) * (v ^ α - 1) := by
  dsimp only [mulinacciFisherClosed]; field_simp [hα, hγ]; ring

private lemma mulinacci_shifted_bracket (α γ α₁ α₂ t : ℝ) {w : ℝ} (hα : α ≠ 0) (hγ : γ ≠ 0)
    (hw : 0 < w) :
    2 * (t + Real.log w) + (1 / (γ / α)) *
      (mulinacciFisherClosed α γ α₁ (w / Real.exp (-t)) +
        mulinacciFisherClosed α γ α₂ (w / Real.exp (-t))) =
      ((α₁ + α₂) / α) * ((w / Real.exp (-t)) ^ α - 1) := by
  have hlog : Real.log (w / Real.exp (-t)) = t + Real.log w := by
    rw [Real.log_div hw.ne' (Real.exp_pos _).ne', Real.log_exp]; ring
  rw [← hlog, mulinacci_ricciBracket_eq hα hγ]

/-- On the diagonal with equal marginal parameters `γ ≠ 0`, `mulinacciWeakLmp γ γ α₁ α₂ t t`
equals `exp (-t)` for any weights `α₁, α₂`. -/
theorem mulinacciWeakLmp_same_diag {γ α₁ α₂ t : ℝ} (hγ : γ ≠ 0) :
    mulinacciWeakLmp γ γ α₁ α₂ t t = Real.exp (-t) := by
  rw [mulinacciWeakLmp_diag]; congr 1; field_simp [hγ]

private lemma rpow_div_expNeg_of_log {w t p : ℝ} (hw : 0 < w) :
    (w / Real.exp (-t)) ^ p = Real.exp (t * p + p * Real.log w) := by
  rw [div_eq_mul_inv, ← Real.exp_neg, neg_neg, mul_comm, Real.mul_rpow (Real.exp_pos _).le hw.le,
    ← Real.exp_mul, Real.rpow_def_of_pos hw, ← Real.exp_add]
  congr 1; ring

private lemma rpow_div_expNeg_of_rpow {q α γ t p : ℝ} (hq : 0 < q) :
    ((q ^ (α / γ)) / Real.exp (-t)) ^ p = Real.exp (t * p) * q ^ ((α / γ) * p) := by
  rw [div_eq_mul_inv, ← Real.exp_neg, neg_neg, mul_comm,
    Real.mul_rpow (Real.exp_pos _).le (Real.rpow_pos_of_pos hq _).le, ← Real.exp_mul,
    ← Real.rpow_mul hq.le]

private lemma gammaMix_eval_data {a α γ t s : ℝ} (ha : 0 < a) (hα : 0 < α) (hγ : 0 < γ)
    (ht : 0 ≤ t) (hs : 0 < s) :
    let h := gammaMixGen a α γ
    let hInv : ℝ → ℝ := fun y ↦ Real.exp ((α / γ) * (1 - y ^ (-1 / a)))
    let h' : ℝ → ℝ := fun w ↦ (a * γ / (α * w)) * (1 - (γ / α) * Real.log w) ^ (-a - 1)
    let w : ℝ := hInv (s * h (Real.exp (-t)))
    0 < w ∧
      (w / Real.exp (-t)) ^ α =
        Real.exp (t * α + (α ^ 2 / γ) * (1 - s ^ (-1 / a) * (1 + (γ / α) * t))) ∧
      (w / Real.exp (-t)) ^ γ =
        Real.exp (t * γ + α * (1 - s ^ (-1 / a) * (1 + (γ / α) * t))) ∧
      h' w * w / h (Real.exp (-t)) =
        (a * γ / α) * s ^ ((a + 1) / a) * (1 + (γ / α) * t) ^ (-1 : ℝ) := by
  intro h hInv h' w
  have hbt_pos : 0 < 1 + (γ / α) * t := by
    have := mul_nonneg (div_nonneg hγ.le hα.le) ht; linarith
  have hht : h (Real.exp (-t)) = (1 + (γ / α) * t) ^ (-a) := by
    have hG := mulinacciWeakLmp_same_diag (α₁ := 1 / 3) (α₂ := 1 / 3) (t := t) hγ.ne'
    have hsum : (1 / 3 : ℝ) * Real.exp (γ * t) + 1 / 3 * Real.exp (γ * t) +
        (1 - 1 / 3 - 1 / 3) * Real.exp (γ * max t t) = Real.exp (γ * t) := by
      rw [max_self]; ring
    have hs := gammaMixSurvival_eq_closed (a := a) hα hγ (by norm_num : (0 : ℝ) < 1 / 3)
      (by norm_num : (0 : ℝ) < 1 / 3) (by norm_num : (1 / 3 : ℝ) + 1 / 3 ≤ 1) (x := t) (y := t)
    dsimp only [h]; rw [← hG, ← hs.1, hs.2, hsum, Real.log_exp]; congr 1; ring
  have hw_pos : 0 < w := Real.exp_pos _
  have hw_pow : (s * h (Real.exp (-t))) ^ (-1 / a) = s ^ (-1 / a) * (1 + (γ / α) * t) := by
    rw [hht, Real.mul_rpow hs.le (Real.rpow_nonneg hbt_pos.le _), ← Real.rpow_mul hbt_pos.le,
      show (-a) * (-1 / a) = 1 by field_simp [ha.ne'], Real.rpow_one]
  have hlog_w : Real.log w = (α / γ) * (1 - s ^ (-1 / a) * (1 + (γ / α) * t)) := by
    dsimp only [w, hInv]; rw [Real.log_exp, hw_pow]
  have hbase_w : 1 - (γ / α) * Real.log w = s ^ (-1 / a) * (1 + (γ / α) * t) := by
    rw [hlog_w]; field_simp [hα.ne', hγ.ne']; ring
  refine ⟨hw_pos, ?_, ?_, ?_⟩
  · rw [rpow_div_expNeg_of_log hw_pos, hlog_w]; congr 1; field_simp [hγ.ne']
  · rw [rpow_div_expNeg_of_log hw_pos, hlog_w]; congr 1; field_simp [hγ.ne']
  · dsimp only [h']
    rw [hbase_w, hht, Real.mul_rpow (Real.rpow_nonneg hs.le _) hbt_pos.le, ← Real.rpow_mul hs.le,
      show (-1 / a) * (-a - 1) = (a + 1) / a by field_simp [ha.ne']; ring,
      Real.rpow_sub_one hbt_pos.ne', Real.rpow_neg_one]
    field_simp [hα.ne', hw_pos.ne', (Real.rpow_pos_of_pos hbt_pos a).ne']

private lemma stableMix_eval_data {a α γ t s : ℝ} (ha : 0 < a) (hα : 0 < α) (hγ : 0 < γ)
    (ht : 0 ≤ t) (hs0 : 0 < s) (hs1 : s < 1) :
    let h := stableMixGen a α γ
    let hInv : ℝ → ℝ := fun y ↦ Real.exp (-(α / γ) * (-Real.log y) ^ (1 / a))
    let h' : ℝ → ℝ := fun w ↦ (a * γ / (α * w)) * stableMixGen a α γ w *
      ((γ / α) * Real.log (1 / w)) ^ (a - 1)
    let w : ℝ := hInv (s * h (Real.exp (-t)))
    0 < w ∧
      (w / Real.exp (-t)) ^ α =
        Real.exp (t * α - α ^ 2 * ((t * γ / α) ^ a - Real.log s) ^ (1 / a) / γ) ∧
      (w / Real.exp (-t)) ^ γ =
        Real.exp (t * γ - α * ((t * γ / α) ^ a - Real.log s) ^ (1 / a)) ∧
      h' w * w / h (Real.exp (-t)) =
        (a * γ / α) * s * ((t * γ / α) ^ a - Real.log s) ^ ((a - 1) / a) := by
  intro h hInv h' w
  have hht : h (Real.exp (-t)) = Real.exp (-((t * γ) / α) ^ a) := by
    have hG := mulinacciWeakLmp_same_diag (α₁ := 1 / 3) (α₂ := 1 / 3) (t := t) hγ.ne'
    have hsum : (1 / 3 : ℝ) * Real.exp (γ * t) + 1 / 3 * Real.exp (γ * t) +
        (1 - 1 / 3 - 1 / 3) * Real.exp (γ * max t t) = Real.exp (γ * t) := by
      rw [max_self]; ring
    have hs := stableMixSurvival_eq_closed (a := a) hα hγ (by norm_num : (0 : ℝ) < 1 / 3)
      (by norm_num : (0 : ℝ) < 1 / 3) (by norm_num : (1 / 3 : ℝ) + 1 / 3 ≤ 1) ht ht
    dsimp only [h]; rw [← hG, ← hs.1, hs.2, hsum, Real.log_exp]; congr 1; ring_nf
  have hneg_log_prod : -Real.log (s * h (Real.exp (-t))) = (t * γ / α) ^ a - Real.log s := by
    rw [hht, Real.log_mul hs0.ne' (Real.exp_pos _).ne', Real.log_exp]; ring
  have hL_pos : 0 < (t * γ / α) ^ a - Real.log s := by
    have := Real.rpow_nonneg (div_nonneg (mul_nonneg ht hγ.le) hα.le) a
    linarith [Real.log_neg hs0 hs1]
  have hw_pos : 0 < w := Real.exp_pos _
  have hlog_w : Real.log w = -(α / γ) * ((t * γ / α) ^ a - Real.log s) ^ (1 / a) := by
    dsimp only [w, hInv]; rw [Real.log_exp, hneg_log_prod]
  have hbase_w : (γ / α) * Real.log (1 / w) = ((t * γ / α) ^ a - Real.log s) ^ (1 / a) := by
    rw [one_div, Real.log_inv, hlog_w]; field_simp [hα.ne', hγ.ne']
  have hhw_val : stableMixGen a α γ w = s * h (Real.exp (-t)) := by
    let z : ℝ := -Real.log w
    have hlog_w0 : Real.log w < 0 := by
      rw [hlog_w]
      exact mul_neg_of_neg_of_pos (neg_neg_of_pos (div_pos hα hγ))
        (Real.rpow_pos_of_pos hL_pos _)
    have hz_nn : 0 ≤ z := neg_nonneg.mpr hlog_w0.le
    have hG0 := mulinacciWeakLmp_same_diag (α₁ := 1 / 3) (α₂ := 1 / 3) (t := z) hγ.ne'
    have hsum0 : (1 / 3 : ℝ) * Real.exp (γ * z) + 1 / 3 * Real.exp (γ * z) +
        (1 - 1 / 3 - 1 / 3) * Real.exp (γ * max z z) = Real.exp (γ * z) := by
      rw [max_self]; ring
    have hs_eq := stableMixSurvival_eq_closed (a := a) hα hγ
      (by norm_num : (0 : ℝ) < 1 / 3) (by norm_num : (0 : ℝ) < 1 / 3)
      (by norm_num : (1 / 3 : ℝ) + 1 / 3 ≤ 1) hz_nn hz_nn
    have hG : mulinacciWeakLmp γ γ (1 / 3) (1 / 3) z z = w := by
      rw [hG0, ← Real.exp_log hw_pos]; congr 1; dsimp only [z]; ring
    have hpow_z : ((1 / α) * (γ * z)) ^ a = -Real.log (s * h (Real.exp (-t))) := by
      have hzα : (1 / α) * (γ * z) = ((t * γ / α) ^ a - Real.log s) ^ (1 / a) := by
        dsimp only [z]; rw [hlog_w]
        rw [show (1 / α) * (γ * -(-(α / γ) * ((t * γ / α) ^ a - Real.log s) ^ (1 / a))) =
          ((α * α⁻¹) * (γ * γ⁻¹)) * ((t * γ / α) ^ a - Real.log s) ^ (1 / a) by ring,
          mul_inv_cancel₀ hα.ne', mul_inv_cancel₀ hγ.ne', one_mul, one_mul]
      rw [hzα, ← Real.rpow_mul hL_pos.le, one_div_mul_cancel ha.ne', Real.rpow_one,
        hneg_log_prod]
    have hprod_pos : 0 < s * h (Real.exp (-t)) := by
      rw [hht]; exact mul_pos hs0 (Real.exp_pos _)
    rw [← hG, ← hs_eq.1, hs_eq.2, hsum0, Real.log_exp, hpow_z, neg_neg, Real.exp_log hprod_pos]
  refine ⟨hw_pos, ?_, ?_, ?_⟩
  · rw [rpow_div_expNeg_of_log hw_pos, hlog_w]; congr 1; field_simp [hγ.ne']; ring
  · rw [rpow_div_expNeg_of_log hw_pos, hlog_w]; congr 1; field_simp [hγ.ne']; ring
  · dsimp only [h']
    rw [hhw_val, hbase_w, ← Real.rpow_mul hL_pos.le,
      show (1 / a) * (a - 1) = (a - 1) / a by field_simp [ha.ne']]
    have hht_ne : h (Real.exp (-t)) ≠ 0 := by rw [hht]; exact (Real.exp_pos _).ne'
    field_simp [hα.ne', hw_pos.ne', hht_ne]

private lemma sibuyaMix_eval_data {a α γ t s : ℝ} (ha0 : 0 < a) (hα : 0 < α) (hγ : 0 < γ)
    (ht : 0 ≤ t) (hs0 : 0 < s) (hs1 : s < 1) :
    let h := sibuyaMixGen a α γ
    let hInv : ℝ → ℝ := fun y ↦ (1 - (1 - y) ^ (1 / a)) ^ (α / γ)
    let h' : ℝ → ℝ := fun w ↦ (a * γ / α) * w ^ (γ / α - 1) * (1 - w ^ (γ / α)) ^ (a - 1)
    let w : ℝ := hInv (s * h (Real.exp (-t)))
    let vt : ℝ := 1 - (1 - Real.exp (-(t * γ / α))) ^ a
    0 < vt ∧ 0 < w ∧
      (w / Real.exp (-t)) ^ α = Real.exp (t * α) * (1 - (1 - s * vt) ^ (1 / a)) ^ (α ^ 2 / γ) ∧
      (w / Real.exp (-t)) ^ γ = Real.exp (t * γ) * (1 - (1 - s * vt) ^ (1 / a)) ^ α ∧
      h' w * w / h (Real.exp (-t)) =
        (a * γ / (α * vt)) * (1 - (1 - s * vt) ^ (1 / a)) * (1 - s * vt) ^ ((a - 1) / a) := by
  intro h hInv h' w vt
  have hht : h (Real.exp (-t)) = vt := by
    have hG := mulinacciWeakLmp_same_diag (α₁ := 1 / 3) (α₂ := 1 / 3) (t := t) hγ.ne'
    have hsum : (1 / 3 : ℝ) * Real.exp (γ * t) + 1 / 3 * Real.exp (γ * t) +
        (1 - 1 / 3 - 1 / 3) * Real.exp (γ * max t t) = Real.exp (γ * t) := by
      rw [max_self]; ring
    have hs := sibuyaMixSurvival_eq_closed (a := a) (α := α) hγ.ne'
      (by norm_num : (0 : ℝ) < 1 / 3) (by norm_num : (0 : ℝ) < 1 / 3)
      (by norm_num : (1 / 3 : ℝ) + 1 / 3 ≤ 1) (x := t) (y := t)
    dsimp only [h, vt]; rw [← hG, ← hs.1, hs.2, hsum, ← Real.exp_mul]; congr 4; ring
  have hexp_pos : 0 < Real.exp (-(t * γ / α)) := Real.exp_pos _
  have hexp_le : Real.exp (-(t * γ / α)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg (mul_nonneg ht hγ.le) hα.le))
  have hvt_pos : 0 < vt := by
    dsimp only [vt]; linarith [Real.rpow_lt_one (show 0 ≤ 1 - Real.exp (-(t * γ / α)) by linarith)
      (show 1 - Real.exp (-(t * γ / α)) < 1 by linarith) ha0]
  have hvt_le : vt ≤ 1 := by
    dsimp only [vt]
    linarith [Real.rpow_nonneg (show 0 ≤ 1 - Real.exp (-(t * γ / α)) by linarith) a]
  have h1svt_pos : 0 < 1 - s * vt := by nlinarith
  have hbase_pos : 0 < 1 - (1 - s * vt) ^ (1 / a) := by
    have hr := Real.rpow_lt_one h1svt_pos.le (show 1 - s * vt < 1 by nlinarith)
      (one_div_pos.mpr ha0)
    linarith
  have hw_eq : w = (1 - (1 - s * vt) ^ (1 / a)) ^ (α / γ) := by dsimp only [w, hInv]; rw [hht]
  have hw_pos : 0 < w := hw_eq ▸ Real.rpow_pos_of_pos hbase_pos (α / γ)
  have hw_pow_γα : w ^ (γ / α) = 1 - (1 - s * vt) ^ (1 / a) := by
    rw [hw_eq, ← Real.rpow_mul hbase_pos.le,
      show (α / γ) * (γ / α) = 1 by field_simp [hα.ne', hγ.ne'], Real.rpow_one]
  refine ⟨hvt_pos, hw_pos, ?_, ?_, ?_⟩
  · rw [hw_eq, rpow_div_expNeg_of_rpow hbase_pos]; congr 2; field_simp [hγ.ne']
  · rw [hw_eq, rpow_div_expNeg_of_rpow hbase_pos]; congr 2; field_simp [hγ.ne']
  · dsimp only [h']; rw [hht]
    have hw_mul : w ^ (γ / α - 1) * w = w ^ (γ / α) := by
      rw [← Real.rpow_add_one hw_pos.ne', sub_add_cancel]
    have h1 : a * γ / α * w ^ (γ / α - 1) * (1 - w ^ (γ / α)) ^ (a - 1) * w / vt =
        (a * γ / (α * vt)) * (w ^ (γ / α - 1) * w) * (1 - w ^ (γ / α)) ^ (a - 1) := by
      field_simp [hα.ne', hvt_pos.ne']
    rw [h1, hw_mul, hw_pow_γα,
      show 1 - (1 - (1 - s * vt) ^ (1 / a)) = (1 - s * vt) ^ (1 / a) by ring,
      ← Real.rpow_mul h1svt_pos.le,
      show (1 / a) * (a - 1) = (a - 1) / a by field_simp [ha0.ne']]

private lemma logSeriesMix_eval_data {θ α γ t s : ℝ} (hθ0 : -1 < θ) (hθ1 : θ < 0)
    (hα : 0 < α) (hγ : 0 < γ) (ht : 0 ≤ t) (hs0 : 0 < s) :
    let h := logSeriesMixGen θ α γ
    let hInv : ℝ → ℝ := fun y ↦ (((θ + 1) ^ y - 1) / θ) ^ (α / γ)
    let h' : ℝ → ℝ := fun w ↦ (θ * (γ / α) * w ^ (γ / α - 1)) /
      ((1 + θ * w ^ (γ / α)) * Real.log (θ + 1))
    let w : ℝ := hInv (s * h (Real.exp (-t)))
    let b : ℝ := θ * Real.exp (-t * γ / α) + 1
    0 < b ^ s ∧ Real.log b ≠ 0 ∧ 0 < w ∧
      (w / Real.exp (-t)) ^ α = Real.exp (t * α) * ((b ^ s - 1) / θ) ^ (α ^ 2 / γ) ∧
      (w / Real.exp (-t)) ^ γ = Real.exp (t * γ) * ((b ^ s - 1) / θ) ^ α ∧
      h' w * w / h (Real.exp (-t)) = (γ * (b ^ s - 1)) / (α * b ^ s * Real.log b) := by
  intro h hInv h' w b
  have hθp1_pos : 0 < θ + 1 := by linarith
  have hlog_θp1_ne : Real.log (θ + 1) ≠ 0 := (Real.log_neg hθp1_pos (by linarith)).ne
  have hexp_pos : 0 < Real.exp (-t * γ / α) := Real.exp_pos _
  have hexp_le : Real.exp (-t * γ / α) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by nlinarith) hα.le)
  have hb_pos : 0 < b := by dsimp only [b]; nlinarith
  have hb_lt : b < 1 := by dsimp only [b]; nlinarith
  have hlog_b_ne : Real.log b ≠ 0 := (Real.log_neg hb_pos hb_lt).ne
  have hbs_pos : 0 < b ^ s := Real.rpow_pos_of_pos hb_pos s
  have hq_pos : 0 < (b ^ s - 1) / θ :=
    div_pos_of_neg_of_neg (by linarith [Real.rpow_lt_one hb_pos.le hb_lt hs0]) hθ1
  have hht : h (Real.exp (-t)) = Real.log b / Real.log (θ + 1) := by
    have hG := mulinacciWeakLmp_same_diag (α₁ := 1 / 3) (α₂ := 1 / 3) (t := t) hγ.ne'
    have hsum : (1 / 3 : ℝ) * Real.exp (γ * t) + 1 / 3 * Real.exp (γ * t) +
        (1 - 1 / 3 - 1 / 3) * Real.exp (γ * max t t) = Real.exp (γ * t) := by
      rw [max_self]; ring
    have hs := logSeriesMixSurvival_eq_closed (θ := θ) (α := α) hγ.ne'
      (by norm_num : (0 : ℝ) < 1 / 3) (by norm_num : (0 : ℝ) < 1 / 3)
      (by norm_num : (1 / 3 : ℝ) + 1 / 3 ≤ 1) (x := t) (y := t)
    dsimp only [h, b]; rw [← hG, ← hs.1, hs.2, hsum, ← Real.exp_mul, add_comm (1 : ℝ)]
    rw [show γ * t * (-1 / α) = -t * γ / α by ring]
  have hpow_prod : (θ + 1) ^ (s * h (Real.exp (-t))) = b ^ s := by
    rw [hht, Real.rpow_def_of_pos hθp1_pos, Real.rpow_def_of_pos hb_pos]
    congr 1; field_simp [hlog_θp1_ne]
  have hw_eq : w = ((b ^ s - 1) / θ) ^ (α / γ) := by dsimp only [w, hInv]; rw [hpow_prod]
  have hw_pos : 0 < w := hw_eq ▸ Real.rpow_pos_of_pos hq_pos (α / γ)
  have hw_pow_γα : w ^ (γ / α) = (b ^ s - 1) / θ := by
    rw [hw_eq, ← Real.rpow_mul hq_pos.le,
      show (α / γ) * (γ / α) = 1 by field_simp [hα.ne', hγ.ne'], Real.rpow_one]
  refine ⟨hbs_pos, hlog_b_ne, hw_pos, ?_, ?_, ?_⟩
  · rw [hw_eq, rpow_div_expNeg_of_rpow hq_pos]; congr 2; field_simp [hγ.ne']
  · rw [hw_eq, rpow_div_expNeg_of_rpow hq_pos]; congr 2; field_simp [hγ.ne']
  · dsimp only [h']
    have hw_mul : w ^ (γ / α - 1) * w = w ^ (γ / α) := by
      rw [← Real.rpow_add_one hw_pos.ne', sub_add_cancel]
    have hnum : θ * (γ / α) * w ^ (γ / α - 1) / ((1 + θ * w ^ (γ / α)) * Real.log (θ + 1)) *
        w / h (Real.exp (-t)) = (γ / α) * (θ * (w ^ (γ / α - 1) * w)) /
          ((1 + θ * w ^ (γ / α)) * Real.log (θ + 1) * h (Real.exp (-t))) := by
      rw [div_mul_eq_mul_div, div_div]; ring
    rw [hnum, hw_mul, hw_pow_γα, hht, mul_div_cancel₀ _ hθ1.ne, add_sub_cancel]
    field_simp [hα.ne', hlog_θp1_ne, hbs_pos.ne', hlog_b_ne]

/-- Closed-form time-dependent Kendall function for Gamma `(a, 1)` mixing (Example 5.1, item 1,
line 532). -/
def gammaMixKendallFun (a α γ α₁ α₂ t s : ℝ) : ℝ :=
  s - (a * γ * (α₁ + α₂) / α ^ 2) * s ^ ((a + 1) / a) * (1 + (γ / α) * t) ^ (-1 : ℝ) *
    (Real.exp (t * α + (α ^ 2 / γ) * (1 - s ^ (-1 / a) * (1 + (γ / α) * t))) - 1)

/-- **Example 5.1, item 1** (line 532): `timeDependentKendallFun` for `gammaMixGen`. -/
theorem timeDependentKendallFun_gammaMix {a α γ α₁ α₂ t s : ℝ} (ha : 0 < a) (hα : 0 < α)
    (hγ : 0 < γ) (ht : 0 ≤ t) (hs : 0 < s) :
    let h := gammaMixGen a α γ
    let hInv : ℝ → ℝ := fun y ↦ Real.exp ((α / γ) * (1 - y ^ (-1 / a)))
    let h' : ℝ → ℝ := fun w ↦ (a * γ / (α * w)) * (1 - (γ / α) * Real.log w) ^ (-a - 1)
    timeDependentKendallFun h hInv h' (γ / α)
      (mulinacciFisherClosed α γ α₁) (mulinacciFisherClosed α γ α₂) t s =
      gammaMixKendallFun a α γ α₁ α₂ t s := by
  intro h hInv h'
  obtain ⟨hw_pos, hvα, _, hhw⟩ := gammaMix_eval_data ha hα hγ ht hs
  rw [timeDependentKendallFun_eq_shifted h hInv h' (γ / α) _ _ t s rfl hw_pos,
    mulinacci_shifted_bracket α γ α₁ α₂ t hα.ne' hγ.ne' hw_pos, hvα, hhw, gammaMixKendallFun]
  ring

/-- Sharp repaired closed-form time-dependent Kendall function for Gamma `(a, 1)` mixing
under `\bar F(x, y) = h(\bar G_{\gamma,\gamma,\alpha_1,\alpha_2}(x, y))` with `\lambda = 1`
(Example 5.1, item 1, line 532). -/
def gammaMixKendallFunRepaired (a α γ α₁ α₂ t s : ℝ) : ℝ :=
  s - (a * (α₁ + α₂) / α) * s ^ ((a + 1) / a) * (1 + (γ / α) * t) ^ (-1 : ℝ) *
    (Real.exp (t * γ + α * (1 - s ^ (-1 / a) * (1 + (γ / α) * t))) - 1)

/-- **Example 5.1, item 1 (repaired)** (line 532): `timeDependentKendallFun` for
`gammaMixGen` with baseline `\lambda = 1` and `J_i^{\gamma,\gamma}`. -/
theorem timeDependentKendallFun_gammaMix_repaired {a α γ α₁ α₂ t s : ℝ} (ha : 0 < a)
    (hα : 0 < α) (hγ : 0 < γ) (ht : 0 ≤ t) (hs : 0 < s) :
    let h := gammaMixGen a α γ
    let hInv : ℝ → ℝ := fun y ↦ Real.exp ((α / γ) * (1 - y ^ (-1 / a)))
    let h' : ℝ → ℝ := fun w ↦ (a * γ / (α * w)) * (1 - (γ / α) * Real.log w) ^ (-a - 1)
    timeDependentKendallFun h hInv h' 1
      (mulinacciFisherClosed γ γ α₁) (mulinacciFisherClosed γ γ α₂) t s =
      gammaMixKendallFunRepaired a α γ α₁ α₂ t s := by
  intro h hInv h'
  obtain ⟨hw_pos, _, hvγ, hhw⟩ := gammaMix_eval_data ha hα hγ ht hs
  have hbr := mulinacci_shifted_bracket γ γ α₁ α₂ t hγ.ne' hγ.ne' hw_pos
  rw [div_self hγ.ne'] at hbr
  rw [timeDependentKendallFun_eq_shifted h hInv h' 1 _ _ t s rfl hw_pos, hbr, hvγ, hhw,
    gammaMixKendallFunRepaired]
  field_simp [hα.ne', hγ.ne']

/-- Closed-form time-dependent Kendall function for Stable `(a)` mixing (Example 5.1, item 2,
line 537). -/
def stableMixKendallFun (a α γ α₁ α₂ t s : ℝ) : ℝ :=
  s * (1 - (a * γ / α ^ 2) * (α₂ + α₁) *
    ((t * γ / α) ^ a - Real.log s) ^ ((a - 1) / a) *
    (Real.exp (t * α - α ^ 2 * ((t * γ / α) ^ a - Real.log s) ^ (1 / a) / γ) - 1))

/-- **Example 5.1, item 2** (line 537): `timeDependentKendallFun` for `stableMixGen`. -/
theorem timeDependentKendallFun_stableMix {a α γ α₁ α₂ t s : ℝ} (ha : 0 < a) (hα : 0 < α)
    (hγ : 0 < γ) (ht : 0 ≤ t) (hs0 : 0 < s) (hs1 : s < 1) :
    let h := stableMixGen a α γ
    let hInv : ℝ → ℝ := fun y ↦ Real.exp (-(α / γ) * (-Real.log y) ^ (1 / a))
    let h' : ℝ → ℝ := fun w ↦ (a * γ / (α * w)) * stableMixGen a α γ w *
      ((γ / α) * Real.log (1 / w)) ^ (a - 1)
    timeDependentKendallFun h hInv h' (γ / α)
      (mulinacciFisherClosed α γ α₁) (mulinacciFisherClosed α γ α₂) t s =
      stableMixKendallFun a α γ α₁ α₂ t s := by
  intro h hInv h'
  obtain ⟨hw_pos, hvα, _, hhw⟩ := stableMix_eval_data ha hα hγ ht hs0 hs1
  rw [timeDependentKendallFun_eq_shifted h hInv h' (γ / α) _ _ t s rfl hw_pos,
    mulinacci_shifted_bracket α γ α₁ α₂ t hα.ne' hγ.ne' hw_pos, hvα, hhw, stableMixKendallFun]
  ring

/-- Sharp repaired closed-form time-dependent Kendall function for Stable `(a)` mixing
under `\bar F(x, y) = h(\bar G_{\gamma,\gamma,\alpha_1,\alpha_2}(x, y))` with `\lambda = 1`
(Example 5.1, item 2, line 537). -/
def stableMixKendallFunRepaired (a α γ α₁ α₂ t s : ℝ) : ℝ :=
  s * (1 - (a / α) * (α₂ + α₁) *
    ((t * γ / α) ^ a - Real.log s) ^ ((a - 1) / a) *
    (Real.exp (t * γ - α * ((t * γ / α) ^ a - Real.log s) ^ (1 / a)) - 1))

/-- **Example 5.1, item 2 (repaired)** (line 537): `timeDependentKendallFun` for
`stableMixGen` with baseline `\lambda = 1` and `J_i^{\gamma,\gamma}`. -/
theorem timeDependentKendallFun_stableMix_repaired {a α γ α₁ α₂ t s : ℝ} (ha : 0 < a)
    (hα : 0 < α) (hγ : 0 < γ) (ht : 0 ≤ t) (hs0 : 0 < s) (hs1 : s < 1) :
    let h := stableMixGen a α γ
    let hInv : ℝ → ℝ := fun y ↦ Real.exp (-(α / γ) * (-Real.log y) ^ (1 / a))
    let h' : ℝ → ℝ := fun w ↦ (a * γ / (α * w)) * stableMixGen a α γ w *
      ((γ / α) * Real.log (1 / w)) ^ (a - 1)
    timeDependentKendallFun h hInv h' 1
      (mulinacciFisherClosed γ γ α₁) (mulinacciFisherClosed γ γ α₂) t s =
      stableMixKendallFunRepaired a α γ α₁ α₂ t s := by
  intro h hInv h'
  obtain ⟨hw_pos, _, hvγ, hhw⟩ := stableMix_eval_data ha hα hγ ht hs0 hs1
  have hbr := mulinacci_shifted_bracket γ γ α₁ α₂ t hγ.ne' hγ.ne' hw_pos
  rw [div_self hγ.ne'] at hbr
  rw [timeDependentKendallFun_eq_shifted h hInv h' 1 _ _ t s rfl hw_pos, hbr, hvγ, hhw]
  rw [stableMixKendallFunRepaired]; field_simp [hα.ne', hγ.ne']; ring

/-- Closed-form time-dependent Kendall function for Sibuya `(a)` mixing (Example 5.1, item 3,
lines 542–545). -/
def sibuyaMixKendallFun (a α γ α₁ α₂ t s : ℝ) : ℝ :=
  let vt := 1 - (1 - Real.exp (-(t * γ / α))) ^ a
  s - (a * (α₂ + α₁) * γ / (α ^ 2 * vt)) *
    (Real.exp (t * α) * (1 - (1 - s * vt) ^ (1 / a)) ^ (α ^ 2 / γ) - 1) *
    (1 - (1 - s * vt) ^ (1 / a)) * (1 - s * vt) ^ ((a - 1) / a)

/-- **Example 5.1, item 3** (lines 542–545): `timeDependentKendallFun` for `sibuyaMixGen`. -/
theorem timeDependentKendallFun_sibuyaMix {a α γ α₁ α₂ t s : ℝ} (ha0 : 0 < a)
    (hα : 0 < α) (hγ : 0 < γ) (ht : 0 ≤ t) (hs0 : 0 < s) (hs1 : s < 1) :
    let h := sibuyaMixGen a α γ
    let hInv : ℝ → ℝ := fun y ↦ (1 - (1 - y) ^ (1 / a)) ^ (α / γ)
    let h' : ℝ → ℝ := fun w ↦ (a * γ / α) * w ^ (γ / α - 1) * (1 - w ^ (γ / α)) ^ (a - 1)
    timeDependentKendallFun h hInv h' (γ / α)
      (mulinacciFisherClosed α γ α₁) (mulinacciFisherClosed α γ α₂) t s =
      sibuyaMixKendallFun a α γ α₁ α₂ t s := by
  intro h hInv h'
  obtain ⟨hvt_pos, hw_pos, hvα, _, hhw⟩ := sibuyaMix_eval_data ha0 hα hγ ht hs0 hs1
  rw [timeDependentKendallFun_eq_shifted h hInv h' (γ / α) _ _ t s rfl hw_pos,
    mulinacci_shifted_bracket α γ α₁ α₂ t hα.ne' hγ.ne' hw_pos, hvα, hhw, sibuyaMixKendallFun]
  field_simp [hα.ne', hvt_pos.ne']; ring

/-- Sharp repaired closed-form time-dependent Kendall function for Sibuya `(a)` mixing
under `\bar F(x, y) = h(\bar G_{\gamma,\gamma,\alpha_1,\alpha_2}(x, y))` with `\lambda = 1`
(Example 5.1, item 3, lines 542–545). -/
def sibuyaMixKendallFunRepaired (a α γ α₁ α₂ t s : ℝ) : ℝ :=
  let vt := 1 - (1 - Real.exp (-(t * γ / α))) ^ a
  s - (a * (α₂ + α₁) / (α * vt)) *
    (Real.exp (t * γ) * (1 - (1 - s * vt) ^ (1 / a)) ^ α - 1) *
    (1 - (1 - s * vt) ^ (1 / a)) * (1 - s * vt) ^ ((a - 1) / a)

/-- **Example 5.1, item 3 (repaired)** (lines 542–545): `timeDependentKendallFun` for
`sibuyaMixGen` with baseline `\lambda = 1` and `J_i^{\gamma,\gamma}`. -/
theorem timeDependentKendallFun_sibuyaMix_repaired {a α γ α₁ α₂ t s : ℝ} (ha0 : 0 < a)
    (hα : 0 < α) (hγ : 0 < γ) (ht : 0 ≤ t) (hs0 : 0 < s) (hs1 : s < 1) :
    let h := sibuyaMixGen a α γ
    let hInv : ℝ → ℝ := fun y ↦ (1 - (1 - y) ^ (1 / a)) ^ (α / γ)
    let h' : ℝ → ℝ := fun w ↦ (a * γ / α) * w ^ (γ / α - 1) * (1 - w ^ (γ / α)) ^ (a - 1)
    timeDependentKendallFun h hInv h' 1
      (mulinacciFisherClosed γ γ α₁) (mulinacciFisherClosed γ γ α₂) t s =
      sibuyaMixKendallFunRepaired a α γ α₁ α₂ t s := by
  intro h hInv h'
  obtain ⟨hvt_pos, hw_pos, _, hvγ, hhw⟩ := sibuyaMix_eval_data ha0 hα hγ ht hs0 hs1
  have hbr := mulinacci_shifted_bracket γ γ α₁ α₂ t hγ.ne' hγ.ne' hw_pos
  rw [div_self hγ.ne'] at hbr
  rw [timeDependentKendallFun_eq_shifted h hInv h' 1 _ _ t s rfl hw_pos, hbr, hvγ, hhw]
  rw [sibuyaMixKendallFunRepaired]; field_simp [hα.ne', hγ.ne', hvt_pos.ne']; ring

/-- Closed-form time-dependent Kendall function for Logarithmic series mixing with
`\theta \in (-1, 0)` (Example 5.1, item 4, line 549, with positive base
`((θ e^{-t γ / α} + 1)^s - 1) / θ`). -/
def logSeriesMixKendallFun (θ α γ α₁ α₂ t s : ℝ) : ℝ :=
  s - (γ * (α₂ + α₁) * ((θ * Real.exp (-t * γ / α) + 1) ^ s - 1) /
      (α ^ 2 * (θ * Real.exp (-t * γ / α) + 1) ^ s *
        Real.log (θ * Real.exp (-t * γ / α) + 1))) *
    (Real.exp (t * α) * (((θ * Real.exp (-t * γ / α) + 1) ^ s - 1) / θ) ^ (α ^ 2 / γ) - 1)

/-- **Example 5.1, item 4** (line 549): `timeDependentKendallFun` for `logSeriesMixGen`. -/
theorem timeDependentKendallFun_logSeriesMix {θ α γ α₁ α₂ t s : ℝ} (hθ0 : -1 < θ) (hθ1 : θ < 0)
    (hα : 0 < α) (hγ : 0 < γ) (ht : 0 ≤ t) (hs0 : 0 < s) :
    let h := logSeriesMixGen θ α γ
    let hInv : ℝ → ℝ := fun y ↦ (((θ + 1) ^ y - 1) / θ) ^ (α / γ)
    let h' : ℝ → ℝ := fun w ↦ (θ * (γ / α) * w ^ (γ / α - 1)) /
      ((1 + θ * w ^ (γ / α)) * Real.log (θ + 1))
    timeDependentKendallFun h hInv h' (γ / α)
      (mulinacciFisherClosed α γ α₁) (mulinacciFisherClosed α γ α₂) t s =
      logSeriesMixKendallFun θ α γ α₁ α₂ t s := by
  intro h hInv h'
  obtain ⟨_, _, hw_pos, hvα, _, hhhw⟩ := logSeriesMix_eval_data hθ0 hθ1 hα hγ ht hs0
  rw [timeDependentKendallFun_eq_shifted h hInv h' (γ / α) _ _ t s rfl hw_pos,
    mulinacci_shifted_bracket α γ α₁ α₂ t hα.ne' hγ.ne' hw_pos, hvα, hhhw, logSeriesMixKendallFun]
  ring

/-- Sharp repaired closed-form time-dependent Kendall function for Logarithmic series
mixing with `\theta \in (-1, 0)` under
`\bar F(x, y) = h(\bar G_{\gamma,\gamma,\alpha_1,\alpha_2}(x, y))` with `\lambda = 1`
(Example 5.1, item 4, line 549). -/
def logSeriesMixKendallFunRepaired (θ α γ α₁ α₂ t s : ℝ) : ℝ :=
  s - ((α₂ + α₁) * ((θ * Real.exp (-t * γ / α) + 1) ^ s - 1) /
      (α * (θ * Real.exp (-t * γ / α) + 1) ^ s *
        Real.log (θ * Real.exp (-t * γ / α) + 1))) *
    (Real.exp (t * γ) * (((θ * Real.exp (-t * γ / α) + 1) ^ s - 1) / θ) ^ α - 1)

/-- **Example 5.1, item 4 (repaired)** (line 549): `timeDependentKendallFun` for
`logSeriesMixGen` with baseline `\lambda = 1` and `J_i^{\gamma,\gamma}`. -/
theorem timeDependentKendallFun_logSeriesMix_repaired {θ α γ α₁ α₂ t s : ℝ} (hθ0 : -1 < θ)
    (hθ1 : θ < 0) (hα : 0 < α) (hγ : 0 < γ) (ht : 0 ≤ t) (hs0 : 0 < s) :
    let h := logSeriesMixGen θ α γ
    let hInv : ℝ → ℝ := fun y ↦ (((θ + 1) ^ y - 1) / θ) ^ (α / γ)
    let h' : ℝ → ℝ := fun w ↦ (θ * (γ / α) * w ^ (γ / α - 1)) /
      ((1 + θ * w ^ (γ / α)) * Real.log (θ + 1))
    timeDependentKendallFun h hInv h' 1
      (mulinacciFisherClosed γ γ α₁) (mulinacciFisherClosed γ γ α₂) t s =
      logSeriesMixKendallFunRepaired θ α γ α₁ α₂ t s := by
  intro h hInv h'
  obtain ⟨hbs_pos, hlog_b_ne, hw_pos, _, hvγ, hhhw⟩ :=
    logSeriesMix_eval_data hθ0 hθ1 hα hγ ht hs0
  have hbr := mulinacci_shifted_bracket γ γ α₁ α₂ t hγ.ne' hγ.ne' hw_pos
  rw [div_self hγ.ne'] at hbr
  rw [timeDependentKendallFun_eq_shifted h hInv h' 1 _ _ t s rfl hw_pos, hbr, hvγ, hhhw]
  rw [logSeriesMixKendallFunRepaired]; field_simp [hα.ne', hγ.ne', hbs_pos.ne', hlog_b_ne]; ring

/-- Counterexample for **Example 5.1, item 1** (`main.tex:532`): the literal printed Gamma
mixing Kendall formula disagrees with the sharp repaired formula at admissible parameters. -/
theorem example6_gammaMix_printed_ne_repaired :
    gammaMixKendallFun 1 1 2 (1 / 3) (1 / 3) 0 (1 / 2) ≠
      gammaMixKendallFunRepaired 1 1 2 (1 / 3) (1 / 3) 0 (1 / 2) := by
  intro heq
  simp only [gammaMixKendallFun, gammaMixKendallFunRepaired] at heq
  norm_num at heq
  have hexp : Real.exp (-1 : ℝ) = Real.exp (-1 / 2 : ℝ) * Real.exp (-1 / 2 : ℝ) := by
    rw [← Real.exp_add]; congr 1; norm_num
  have hu : Real.exp (-1 / 2 : ℝ) ≠ 1 := by simp
  apply hu
  have hsq : (Real.exp (-1 / 2 : ℝ) - 1) ^ 2 = 0 := by linarith [hexp, heq]
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)

/-- Counterexample for **Example 5.1, item 2** (`main.tex:537`): the literal printed Stable
mixing Kendall formula disagrees with the sharp repaired formula at admissible parameters. -/
theorem example6_stableMix_printed_ne_repaired :
    stableMixKendallFun 1 1 2 (1 / 3) (1 / 3) 0 (1 / 2) ≠
      stableMixKendallFunRepaired 1 1 2 (1 / 3) (1 / 3) 0 (1 / 2) := by
  intro heq
  simp only [stableMixKendallFun, stableMixKendallFunRepaired] at heq
  norm_num at heq
  simp only [neg_div, neg_neg] at heq
  have hexp : Real.exp (Real.log (1 / 2 : ℝ)) =
      Real.exp (Real.log (1 / 2 : ℝ) / 2) * Real.exp (Real.log (1 / 2 : ℝ) / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  have hu : Real.exp (Real.log (1 / 2 : ℝ) / 2) ≠ 1 := by simp; norm_num
  apply hu
  have hsq : (Real.exp (Real.log (1 / 2 : ℝ) / 2) - 1) ^ 2 = 0 := by linarith [hexp, heq]
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)

/-- Counterexample for **Example 5.1, item 3** (`main.tex:542–545`): the literal printed Sibuya
mixing Kendall formula disagrees with the sharp repaired formula at admissible parameters. -/
theorem example6_sibuyaMix_printed_ne_repaired :
    sibuyaMixKendallFun 1 1 2 (1 / 3) (1 / 3) 0 (1 / 2) ≠
      sibuyaMixKendallFunRepaired 1 1 2 (1 / 3) (1 / 3) 0 (1 / 2) := by
  intro heq
  simp only [sibuyaMixKendallFun, sibuyaMixKendallFunRepaired] at heq
  norm_num at heq
  have hr : ((1 / 2 : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = 1 / 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have hval : (1 / 2 : ℝ) ^ (1 / 2 : ℝ) = 3 / 4 := by linarith
  rw [hval] at hr; norm_num at hr

/-- Counterexample for **Example 5.1, item 4** (`main.tex:549`): the literal printed Logarithmic
series mixing Kendall formula disagrees with the sharp repaired formula at admissible
parameters. -/
theorem example6_logSeriesMix_printed_ne_repaired :
    logSeriesMixKendallFun (-3 / 4) 1 2 (1 / 3) (1 / 3) 0 (1 / 2) ≠
      logSeriesMixKendallFunRepaired (-3 / 4) 1 2 (1 / 3) (1 / 3) 0 (1 / 2) := by
  intro heq
  simp only [logSeriesMixKendallFun, logSeriesMixKendallFunRepaired] at heq
  norm_num at heq
  have hlog : Real.log (1 / 4 : ℝ) ≠ 0 := (Real.log_neg (by norm_num) (by norm_num)).ne
  have hden : (1 / 2 : ℝ) * Real.log (1 / 4) ≠ 0 := mul_ne_zero (by norm_num) hlog
  have hmul := congrArg (fun z ↦ (1 / 2 * Real.log (1 / 4)) * z) heq
  field_simp [hden] at hmul
  have hr : ((2 / 3 : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = 2 / 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have hval : (2 / 3 : ℝ) ^ (1 / 2 : ℝ) = 5 / 6 := by linarith
  rw [hval] at hr; norm_num at hr

end Papers.arxiv_2508_05079
