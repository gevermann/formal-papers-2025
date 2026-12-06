module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexsandro A. Ferreira, Gauss M. Cordeiro,
   "The modified odd Burr XII-G family of distributions: Properties and Applications",
   arXiv:2510.17567 (v1), https://arxiv.org/abs/2510.17567. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Definitions for the Modified Odd Burr XII-G (MOBXII-G) Family

This module defines the core mathematical objects of Section 1 of Ferreira and Cordeiro
(`arXiv:2510.17567v1`):

* `mobxiiLink`: the modified odd generator $W(u) = \frac{2u}{2 - u(1 + u)}$ on $[0, 1)$;
* `burrXIIPdf`: the Burr XII generator density
  $r(v; \tau, \lambda) = \tau \lambda v^{\tau - 1} (1 + v^\tau)^{-(\lambda + 1)}$;
* `mobxiiCdf`, `mobxiiPdf`, `mobxiiSurvival`, `mobxiiHrf`: the cumulative distribution function,
  probability density function, survival function, and hazard rate function of the
  $\text{MOBXII-G}(\tau, \lambda)$ family;
* `mollCdf`, `mollPdf`: the modified odd log-logistic-G ($\text{MOLL-G}$) special case at
  $\lambda = 1$;
* `integral_burrXIIPdf`: the T-X generator integral evaluation
  $\int_0^w r(v; \tau, \lambda)\,dv = 1 - (1 + w^\tau)^{-\lambda}$.

## Main declarations

* `mobxiiLink`: modified odd generator link $W(u) = \frac{2u}{2 - u(1 + u)}$.
* `burrXIIPdf`, `integral_burrXIIPdf`: Burr XII generator density and T-X integral identity.
* `mobxiiCdf`, `mobxiiPdf`, `mobxiiSurvival`, `mobxiiHrf`: MOBXII-G CDF, PDF, survival function,
  and hazard rate function.
* `mollCdf`, `mollPdf`: MOLL-G ($\lambda = 1$) CDF and PDF.

## Source correspondence

* Section 1, Equation 1 (lines 66–71) in
  `artigo_MOBXII-G.tex`: `mobxiiLink`, `burrXIIPdf`,
  `integral_burrXIIPdf`.
* Section 1, Equation 2 (lines 72–74) in
  `artigo_MOBXII-G.tex`: `mobxiiCdf`.
* Section 1, Equation 3 (lines 76–78) in
  `artigo_MOBXII-G.tex`: `mobxiiPdf`.
* Section 1, Equation 4 (lines 81–83) in
  `artigo_MOBXII-G.tex`: `mobxiiSurvival`, `mobxiiHrf`.
* Section 1 (unnumbered MOLL-G specialization, line 85) in
  `artigo_MOBXII-G.tex`: `mollCdf`, `mollPdf`.

-/

public section

open MeasureTheory Set

namespace Papers.arxiv_2510_17567

/-! ### Modified odd generator link $W(u)$ -/

/-- The modified odd link function $W(u) = \frac{u}{1 - u(1 + u)/2} = \frac{2u}{2 - u(1 + u)}$
mapping $[0, 1)$ strictly monotonically onto $[0, \infty)$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def mobxiiLink (u : ℝ) : ℝ :=
  2 * u / (2 - u * (1 + u))

/-- Unfolding lemma for `mobxiiLink`. -/
theorem mobxiiLink_def (u : ℝ) :
    mobxiiLink u = 2 * u / (2 - u * (1 + u)) :=
  rfl

/-- Alternative form $W(u) = \frac{u}{1 - u(1 + u)/2}$. -/
theorem mobxiiLink_eq_div_half (u : ℝ) :
    mobxiiLink u = u / (1 - u * (1 + u) / 2) := by
  rw [mobxiiLink_def]
  have h : 2 - u * (1 + u) = 2 * (1 - u * (1 + u) / 2) := by ring
  rw [h, mul_div_mul_left _ _ two_ne_zero]

/-- At $u = 0$, the modified odd link evaluates to $0$. -/
@[simp]
theorem mobxiiLink_zero : mobxiiLink 0 = 0 := by
  simp [mobxiiLink_def]

/-- Factorization of the link denominator: $2 - u(1 + u) = (1 - u)(2 + u)$. -/
private theorem two_sub_mul_one_add_eq (u : ℝ) :
    2 - u * (1 + u) = (1 - u) * (2 + u) := by
  ring

/-- For $u \in (-2, 1)$, the denominator $2 - u(1 + u)$ is strictly positive. -/
theorem two_sub_mul_one_add_pos {u : ℝ} (hu₀ : -2 < u) (hu₁ : u < 1) :
    0 < 2 - u * (1 + u) := by
  rw [two_sub_mul_one_add_eq]
  exact mul_pos (sub_pos.mpr hu₁) (by linarith)

/-- For $u \in [0, 1)$, the denominator $2 - u(1 + u)$ is strictly positive. -/
theorem two_sub_mul_one_add_pos_of_mem_Ico {u : ℝ} (hu₀ : 0 ≤ u) (hu₁ : u < 1) :
    0 < 2 - u * (1 + u) :=
  two_sub_mul_one_add_pos (by linarith) hu₁

/-- For $u \in [0, 1)$, the denominator $2 - u(1 + u)$ is at most $2$. -/
theorem two_sub_mul_one_add_le_two {u : ℝ} (hu₀ : 0 ≤ u) :
    2 - u * (1 + u) ≤ 2 := by
  have : 0 ≤ u * (1 + u) := mul_nonneg hu₀ (by linarith)
  linarith

/-- For $u \in [0, 1)$, `mobxiiLink u` is nonnegative. -/
theorem mobxiiLink_nonneg {u : ℝ} (hu₀ : 0 ≤ u) (hu₁ : u < 1) :
    0 ≤ mobxiiLink u := by
  rw [mobxiiLink_def]
  exact div_nonneg (by linarith) (two_sub_mul_one_add_pos_of_mem_Ico hu₀ hu₁).le

/-- For $u \in (0, 1)$, `mobxiiLink u` is strictly positive. -/
theorem mobxiiLink_pos {u : ℝ} (hu₀ : 0 < u) (hu₁ : u < 1) :
    0 < mobxiiLink u := by
  rw [mobxiiLink_def]
  exact div_pos (by linarith) (two_sub_mul_one_add_pos_of_mem_Ico hu₀.le hu₁)

/-- For $u_1 < u_2$ in $(-2, 1)$, `mobxiiLink u₁ < mobxiiLink u₂`. -/
theorem mobxiiLink_lt_mobxiiLink {u₁ u₂ : ℝ} (h₁ : -2 < u₁) (h₂ : u₂ < 1) (hlt : u₁ < u₂) :
    mobxiiLink u₁ < mobxiiLink u₂ := by
  rw [mobxiiLink_def, mobxiiLink_def]
  have hd₁ : 0 < 2 - u₁ * (1 + u₁) := two_sub_mul_one_add_pos h₁ (hlt.trans h₂)
  have hd₂ : 0 < 2 - u₂ * (1 + u₂) := two_sub_mul_one_add_pos (h₁.trans hlt) h₂
  rw [div_lt_div_iff₀ hd₁ hd₂]
  have hdiff :
      2 * u₂ * (2 - u₁ * (1 + u₁)) - 2 * u₁ * (2 - u₂ * (1 + u₂)) =
        2 * (u₂ - u₁) * (2 + u₁ * u₂) := by
    ring
  have hprod : 0 < 2 + u₁ * u₂ := by
    nlinarith
  nlinarith

/-- Strict monotonicity of `mobxiiLink` on `Set.Ico 0 1`. -/
theorem strictMonoOn_mobxiiLink_Ico : StrictMonoOn mobxiiLink (Set.Ico 0 1) := by
  intro u₁ hu₁ u₂ hu₂ hlt
  exact mobxiiLink_lt_mobxiiLink (by linarith [hu₁.1]) hu₂.2 hlt

/-- Derivative of `mobxiiLink` at any $u \in (-2, 1)$:
$W'(u) = \frac{2(2 + u^2)}{(2 - u(1 + u))^2}$. -/
theorem hasDerivAt_mobxiiLink {u : ℝ} (hu₀ : -2 < u) (hu₁ : u < 1) :
    HasDerivAt mobxiiLink (2 * (2 + u ^ 2) / (2 - u * (1 + u)) ^ 2) u := by
  have hnum : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 u := by
    simpa using (hasDerivAt_id u).const_mul (2 : ℝ)
  have hden : HasDerivAt (fun t : ℝ ↦ 2 - t * (1 + t)) (-(1 + 2 * u)) u := by
    have h1 : HasDerivAt (fun t : ℝ ↦ t * (1 + t)) (1 * (1 + u) + u * (0 + 1)) u :=
      (hasDerivAt_id u).mul ((hasDerivAt_const u (1 : ℝ)).add (hasDerivAt_id u))
    convert (hasDerivAt_const u (2 : ℝ)).sub h1 using 1
    ring
  have hd_ne : 2 - u * (1 + u) ≠ 0 := (two_sub_mul_one_add_pos hu₀ hu₁).ne'
  have hdiv : HasDerivAt (fun t : ℝ ↦ 2 * t / (2 - t * (1 + t)))
      ((2 * (2 - u * (1 + u)) - 2 * u * -(1 + 2 * u)) / (2 - u * (1 + u)) ^ 2) u :=
    hnum.div hden hd_ne
  have heq : (2 * (2 - u * (1 + u)) - 2 * u * -(1 + 2 * u)) / (2 - u * (1 + u)) ^ 2 =
      2 * (2 + u ^ 2) / (2 - u * (1 + u)) ^ 2 := by
    field_simp [hd_ne]
    ring
  rwa [heq] at hdiv

/-- `mobxiiLink` is continuous on `Set.Ioo (-2) 1`. -/
theorem continuousOn_mobxiiLink_Ioo : ContinuousOn mobxiiLink (Set.Ioo (-2) 1) := by
  intro u hu
  have hden : 2 - u * (1 + u) ≠ 0 := (two_sub_mul_one_add_pos hu.1 hu.2).ne'
  have hc1 : ContinuousAt (fun t : ℝ ↦ 2 * t) u := by fun_prop
  have hc2 : ContinuousAt (fun t : ℝ ↦ 2 - t * (1 + t)) u := by fun_prop
  exact (hc1.div hc2 hden).continuousWithinAt

/-! ### Burr XII generator PDF and T-X integral identity -/

/-- The Burr XII generator probability density function
$r(v; \tau, \lambda) = \tau \lambda v^{\tau - 1} (1 + v^\tau)^{-(\lambda + 1)}$ for $v > 0$,
and $0$ for $v \le 0$. -/
@[nolint defsWithUnderscore]
noncomputable def burrXIIPdf (τ lam v : ℝ) : ℝ :=
  if 0 < v then τ * lam * v ^ (τ - 1) * (1 + v ^ τ) ^ (-(lam + 1)) else 0

/-- Evaluation of `burrXIIPdf` for $v > 0$. -/
@[simp]
theorem burrXIIPdf_of_pos {τ lam v : ℝ} (hv : 0 < v) :
    burrXIIPdf τ lam v = τ * lam * v ^ (τ - 1) * (1 + v ^ τ) ^ (-(lam + 1)) := by
  simp only [burrXIIPdf, hv, ↓reduceIte]

/-- Evaluation of `burrXIIPdf` for $v \le 0$. -/
@[simp]
theorem burrXIIPdf_of_nonpos {τ lam v : ℝ} (hv : v ≤ 0) :
    burrXIIPdf τ lam v = 0 := by
  simp only [burrXIIPdf, not_lt.mpr hv, ↓reduceIte]

/-- Antiderivative of `burrXIIPdf τ lam` on $(0, \infty)$:
$\frac{d}{dv}\left(1 - (1 + v^\tau)^{-\lambda}\right) =
\tau \lambda v^{\tau - 1} (1 + v^\tau)^{-(\lambda + 1)}$. -/
theorem hasDerivAt_one_sub_one_add_rpow {τ lam v : ℝ} (hv : 0 < v) :
    HasDerivAt (fun t : ℝ ↦ 1 - (1 + t ^ τ) ^ (-lam))
      (τ * lam * v ^ (τ - 1) * (1 + v ^ τ) ^ (-(lam + 1))) v := by
  have hp : HasDerivAt (fun t : ℝ ↦ t ^ τ) (τ * v ^ (τ - 1)) v :=
    Real.hasDerivAt_rpow_const (Or.inl hv.ne')
  have h1 : HasDerivAt (fun t : ℝ ↦ 1 + t ^ τ) (τ * v ^ (τ - 1)) v :=
    hp.const_add (1 : ℝ)
  have hbase : 0 < 1 + v ^ τ := by linarith [Real.rpow_pos_of_pos hv τ]
  have h2 : HasDerivAt (fun t : ℝ ↦ (1 + t ^ τ) ^ (-lam))
      (τ * v ^ (τ - 1) * (-lam) * (1 + v ^ τ) ^ (-lam - 1)) v :=
    h1.rpow_const (Or.inl hbase.ne')
  have h3 := h2.const_sub (1 : ℝ)
  have heq : -(τ * v ^ (τ - 1) * (-lam) * (1 + v ^ τ) ^ (-lam - 1)) =
      τ * lam * v ^ (τ - 1) * (1 + v ^ τ) ^ (-(lam + 1)) := by
    have hexp : -lam - 1 = -(lam + 1) := by ring
    rw [hexp]
    ring
  rwa [heq] at h3

/-- T-X generator integral identity: for $\tau, \lambda > 0$ and $w \ge 0$,
$\int_0^w r(v; \tau, \lambda)\,dv = 1 - (1 + w^\tau)^{-\lambda}$. -/
theorem integral_burrXIIPdf {τ lam w : ℝ} (hτ : 0 < τ) (hlam : 0 < lam) (hw : 0 ≤ w) :
    ∫ v in (0 : ℝ)..w, burrXIIPdf τ lam v = 1 - (1 + w ^ τ) ^ (-lam) := by
  let F : ℝ → ℝ := fun t ↦ 1 - (1 + t ^ τ) ^ (-lam)
  have hF_cont : ContinuousOn F (Set.Icc 0 w) := by
    refine continuousOn_const.sub (ContinuousOn.rpow_const ?_ ?_)
    · exact continuousOn_const.add
        (continuous_id.continuousOn.rpow_const fun _ _ ↦ Or.inr hτ.le)
    · intro x hx
      left
      linarith [Real.rpow_nonneg hx.1 τ]
  have hF_deriv : ∀ x ∈ Set.Ioo 0 w, HasDerivAt F (burrXIIPdf τ lam x) x := by
    intro x hx
    rw [burrXIIPdf_of_pos hx.1]
    exact hasDerivAt_one_sub_one_add_rpow hx.1
  have h_nonneg : ∀ x ∈ Set.Ioo 0 w, 0 ≤ burrXIIPdf τ lam x := by
    intro x hx
    rw [burrXIIPdf_of_pos hx.1]
    exact mul_nonneg (mul_nonneg (mul_nonneg hτ.le hlam.le) (Real.rpow_nonneg hx.1.le _))
      (Real.rpow_nonneg (by linarith [Real.rpow_nonneg hx.1.le τ]) _)
  have hftc := TauCeti.intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le_of_nonneg
    hw hF_cont hF_deriv h_nonneg
  simpa [F, Real.zero_rpow hτ.ne'] using hftc

/-! ### MOBXII-G CDF, PDF, Survival Function, HRF, and MOLL-G Special Case -/

/-- MOBXII-G cumulative distribution function: for baseline function $G : \mathbb{R} \to \mathbb{R}$
and parameters $\tau, \lambda > 0$,
$F(x) = 1 - \left(1 + \left[\frac{2 G(x)}{2 - G(x)(1 + G(x))}\right]^\tau\right)^{-\lambda}$
for $0 < G(x) < 1$, extended continuously by $0$ for $G(x) \le 0$ and $1$ for $1 \le G(x)$. -/
@[nolint defsWithUnderscore]
noncomputable def mobxiiCdf (G : ℝ → ℝ) (τ lam x : ℝ) : ℝ :=
  if G x ≤ 0 then 0
  else if 1 ≤ G x then 1
  else 1 - (1 + (mobxiiLink (G x)) ^ τ) ^ (-lam)

/-- Unfolding lemma for `mobxiiCdf`. -/
theorem mobxiiCdf_apply (G : ℝ → ℝ) (τ lam x : ℝ) :
    mobxiiCdf G τ lam x =
      if G x ≤ 0 then 0
      else if 1 ≤ G x then 1
      else 1 - (1 + (mobxiiLink (G x)) ^ τ) ^ (-lam) := by
  rw [mobxiiCdf]

/-- Evaluation of `mobxiiCdf` when $G(x) \le 0$. -/
@[simp]
theorem mobxiiCdf_of_le_zero {G : ℝ → ℝ} {x : ℝ} (hGx : G x ≤ 0) (τ lam : ℝ) :
    mobxiiCdf G τ lam x = 0 := by
  simp only [mobxiiCdf, hGx, ↓reduceIte]

/-- Evaluation of `mobxiiCdf` when $1 \le G(x)$. -/
@[simp]
theorem mobxiiCdf_of_one_le {G : ℝ → ℝ} {x : ℝ} (hGx : 1 ≤ G x) (τ lam : ℝ) :
    mobxiiCdf G τ lam x = 1 := by
  simp only [mobxiiCdf, not_le.mpr (by linarith : 0 < G x), hGx, ↓reduceIte]

/-- Evaluation of `mobxiiCdf` on the open support $0 < G(x) < 1$. -/
theorem mobxiiCdf_of_mem_Ioo {G : ℝ → ℝ} {x : ℝ} (hGx₀ : 0 < G x) (hGx₁ : G x < 1)
    (τ lam : ℝ) :
    mobxiiCdf G τ lam x =
      1 - (1 + (2 * G x / (2 - G x * (1 + G x))) ^ τ) ^ (-lam) := by
  simp only [mobxiiCdf, not_le.mpr hGx₀, not_le.mpr hGx₁, ↓reduceIte, mobxiiLink_def]

/-- MOBXII-G probability density function:
$f(x) = \frac{2^\tau \tau \lambda g(x) [2 + G(x)^2] G(x)^{\tau - 1}}
{\{2 - G(x)[1 + G(x)]\}^{\tau + 1}}
\left\{1 + \left[\frac{2 G(x)}{2 - G(x)[1 + G(x)]}\right]^\tau\right\}^{-(\lambda + 1)}$
on $0 < G(x) < 1$, and $0$ otherwise. -/
@[nolint defsWithUnderscore]
noncomputable def mobxiiPdf (G g : ℝ → ℝ) (τ lam x : ℝ) : ℝ :=
  if 0 < G x ∧ G x < 1 then
    (2 ^ τ * τ * lam * g x * (2 + G x ^ 2) * G x ^ (τ - 1) /
      (2 - G x * (1 + G x)) ^ (τ + 1)) *
      (1 + (2 * G x / (2 - G x * (1 + G x))) ^ τ) ^ (-(lam + 1))
  else 0

/-- Evaluation of `mobxiiPdf` on $0 < G(x) < 1$. -/
theorem mobxiiPdf_of_mem_Ioo {G g : ℝ → ℝ} {x : ℝ} (hGx₀ : 0 < G x) (hGx₁ : G x < 1)
    (τ lam : ℝ) :
    mobxiiPdf G g τ lam x =
      (2 ^ τ * τ * lam * g x * (2 + G x ^ 2) * G x ^ (τ - 1) /
        (2 - G x * (1 + G x)) ^ (τ + 1)) *
        (1 + (2 * G x / (2 - G x * (1 + G x))) ^ τ) ^ (-(lam + 1)) := by
  simp only [mobxiiPdf, hGx₀, hGx₁, and_self, ↓reduceIte]

/-- Evaluation of `mobxiiPdf` outside $0 < G(x) < 1$. -/
theorem mobxiiPdf_of_not_mem_Ioo {G g : ℝ → ℝ} {x : ℝ} (hx : ¬ (0 < G x ∧ G x < 1))
    (τ lam : ℝ) :
    mobxiiPdf G g τ lam x = 0 := by
  simp only [mobxiiPdf, hx, ↓reduceIte]

/-- MOBXII-G survival function $S(x) = 1 - F(x)$. -/
@[nolint defsWithUnderscore]
noncomputable def mobxiiSurvival (G : ℝ → ℝ) (τ lam x : ℝ) : ℝ :=
  1 - mobxiiCdf G τ lam x

/-- Unfolding lemma for `mobxiiSurvival`. -/
theorem mobxiiSurvival_apply (G : ℝ → ℝ) (τ lam x : ℝ) :
    mobxiiSurvival G τ lam x = 1 - mobxiiCdf G τ lam x := by
  rw [mobxiiSurvival]

/-- Evaluation of `mobxiiSurvival` on $0 < G(x) < 1$. -/
theorem mobxiiSurvival_of_mem_Ioo {G : ℝ → ℝ} {x : ℝ} (hGx₀ : 0 < G x) (hGx₁ : G x < 1)
    (τ lam : ℝ) :
    mobxiiSurvival G τ lam x =
      (1 + (2 * G x / (2 - G x * (1 + G x))) ^ τ) ^ (-lam) := by
  rw [mobxiiSurvival, mobxiiCdf_of_mem_Ioo hGx₀ hGx₁]
  ring

/-- MOBXII-G hazard rate function:
$h(x) = \frac{2^\tau \tau \lambda g(x) [2 + G(x)^2] G(x)^{\tau - 1}}
{\{2 - G(x)[1 + G(x)]\}^{\tau + 1}}
\left\{1 + \left[\frac{2 G(x)}{2 - G(x)[1 + G(x)]}\right]^\tau\right\}^{-1}$
on $0 < G(x) < 1$, and $0$ otherwise. -/
@[nolint defsWithUnderscore]
noncomputable def mobxiiHrf (G g : ℝ → ℝ) (τ lam x : ℝ) : ℝ :=
  if 0 < G x ∧ G x < 1 then
    (2 ^ τ * τ * lam * g x * (2 + G x ^ 2) * G x ^ (τ - 1) /
      (2 - G x * (1 + G x)) ^ (τ + 1)) *
      (1 + (2 * G x / (2 - G x * (1 + G x))) ^ τ) ^ (-1 : ℝ)
  else 0

/-- Evaluation of `mobxiiHrf` on $0 < G(x) < 1$. -/
theorem mobxiiHrf_of_mem_Ioo {G g : ℝ → ℝ} {x : ℝ} (hGx₀ : 0 < G x) (hGx₁ : G x < 1)
    (τ lam : ℝ) :
    mobxiiHrf G g τ lam x =
      (2 ^ τ * τ * lam * g x * (2 + G x ^ 2) * G x ^ (τ - 1) /
        (2 - G x * (1 + G x)) ^ (τ + 1)) *
        (1 + (2 * G x / (2 - G x * (1 + G x))) ^ τ) ^ (-1 : ℝ) := by
  simp only [mobxiiHrf, hGx₀, hGx₁, and_self, ↓reduceIte]

/-- Modified odd log-logistic-G (MOLL-G) cumulative distribution function ($\lambda = 1$ case):
$F_{\text{MOLL-G}}(x) = \frac{[2 G(x)]^\tau}{[2 G(x)]^\tau + \{2 - G(x)[1 + G(x)]\}^\tau}$
on $0 < G(x) < 1$, extended by $0$ for $G(x) \le 0$ and $1$ for $1 \le G(x)$. -/
@[nolint defsWithUnderscore]
noncomputable def mollCdf (G : ℝ → ℝ) (τ x : ℝ) : ℝ :=
  if G x ≤ 0 then 0
  else if 1 ≤ G x then 1
  else (2 * G x) ^ τ / ((2 * G x) ^ τ + (2 - G x * (1 + G x)) ^ τ)

/-- Evaluation of `mollCdf` when $G(x) \le 0$. -/
@[simp]
theorem mollCdf_of_le_zero {G : ℝ → ℝ} {x : ℝ} (hGx : G x ≤ 0) (τ : ℝ) :
    mollCdf G τ x = 0 := by
  simp only [mollCdf, hGx, ↓reduceIte]

/-- Evaluation of `mollCdf` when $1 \le G(x)$. -/
@[simp]
theorem mollCdf_of_one_le {G : ℝ → ℝ} {x : ℝ} (hGx : 1 ≤ G x) (τ : ℝ) :
    mollCdf G τ x = 1 := by
  simp only [mollCdf, not_le.mpr (by linarith : 0 < G x), hGx, ↓reduceIte]

/-- Evaluation of `mollCdf` on the open support $0 < G(x) < 1$. -/
theorem mollCdf_of_mem_Ioo {G : ℝ → ℝ} {x : ℝ} (hGx₀ : 0 < G x) (hGx₁ : G x < 1) (τ : ℝ) :
    mollCdf G τ x = (2 * G x) ^ τ / ((2 * G x) ^ τ + (2 - G x * (1 + G x)) ^ τ) := by
  simp only [mollCdf, not_le.mpr hGx₀, not_le.mpr hGx₁, ↓reduceIte]

/-- Modified odd log-logistic-G (MOLL-G) probability density function ($\lambda = 1$ case):
$f_{\text{MOLL-G}}(x) = \frac{2^\tau \tau g(x) [2 + G(x)^2] G(x)^{\tau - 1}
\{2 - G(x)[1 + G(x)]\}^{\tau - 1}}{([2 G(x)]^\tau + \{2 - G(x)[1 + G(x)]\}^\tau)^2}$
on $0 < G(x) < 1$, and $0$ otherwise. -/
@[nolint defsWithUnderscore]
noncomputable def mollPdf (G g : ℝ → ℝ) (τ x : ℝ) : ℝ :=
  if 0 < G x ∧ G x < 1 then
    2 ^ τ * τ * g x * (2 + G x ^ 2) * G x ^ (τ - 1) * (2 - G x * (1 + G x)) ^ (τ - 1) /
      ((2 * G x) ^ τ + (2 - G x * (1 + G x)) ^ τ) ^ 2
  else 0

/-- Evaluation of `mollPdf` on $0 < G(x) < 1$. -/
theorem mollPdf_of_mem_Ioo {G g : ℝ → ℝ} {x : ℝ} (hGx₀ : 0 < G x) (hGx₁ : G x < 1) (τ : ℝ) :
    mollPdf G g τ x =
      2 ^ τ * τ * g x * (2 + G x ^ 2) * G x ^ (τ - 1) * (2 - G x * (1 + G x)) ^ (τ - 1) /
        ((2 * G x) ^ τ + (2 - G x * (1 + G x)) ^ τ) ^ 2 := by
  simp only [mollPdf, hGx₀, hGx₁, and_self, ↓reduceIte]

/-- Evaluation of `mollPdf` outside $0 < G(x) < 1$. -/
theorem mollPdf_of_not_mem_Ioo {G g : ℝ → ℝ} {x : ℝ} (hx : ¬ (0 < G x ∧ G x < 1)) (τ : ℝ) :
    mollPdf G g τ x = 0 := by
  simp only [mollPdf, hx, ↓reduceIte]

end Papers.arxiv_2510_17567
