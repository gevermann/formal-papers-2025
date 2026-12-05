module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gareth O. Roberts, Jeffrey S. Rosenthal,
   "Quantifying the Speed-Up from Non-Reversibility in MCMC Tempering Algorithms",
   arXiv:2501.16506, https://arxiv.org/abs/2501.16506. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Cdf.QuantileConvergence
public import PaperLib.Probability.MonteCarlo.GaussianAcceptance
public import TauCeti.Probability.Distributions.Gaussian.Basic
public import TauCeti.Probability.Distributions.Gaussian.Cdf

import PaperLib.Probability.GaussianTail.TaylorBounds
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Application to Tempering Algorithms

This module formalizes the tempering efficiency curves, optimal scaling theorems, speed-up
comparison, and small-spacing asymptotic limits from Section 4 (`\label{sec-temper}`) of Roberts
and Rosenthal, *Quantifying the Speed-Up from Non-Reversibility in MCMC Tempering Algorithms*
(`arXiv:2501.16506`), proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2501.16506».stdNormalCdf`, `Papers.«arxiv-2501.16506».stdNormalInvCdf`,
  `Papers.«arxiv-2501.16506».temperingAcc`, `Papers.«arxiv-2501.16506».temperingRevA`,
  `Papers.«arxiv-2501.16506».temperingRevB`, `Papers.«arxiv-2501.16506».temperingRevC`,
  `Papers.«arxiv-2501.16506».temperingNonrevA`, `Papers.«arxiv-2501.16506».temperingNonrevB`,
  `Papers.«arxiv-2501.16506».temperingNonrevC`, `Papers.«arxiv-2501.16506».temperingEff`,
  `Papers.«arxiv-2501.16506».temperingRevEff`,
  `Papers.«arxiv-2501.16506».temperingNonrevEff`: asymptotic tempering acceptance rate, reversible
  and non-reversible transition probabilities, and diffusion-limit efficiency functionals.
- `Papers.«arxiv-2501.16506».temperingRevEff_eq_of_acc`,
  `Papers.«arxiv-2501.16506».temperingNonrevEff_eq_of_acc`: closed-form efficiency-versus-acceptance
  curves.
- `Papers.«arxiv-2501.16506».existsUnique_temperingRevOpt`,
  `Papers.«arxiv-2501.16506».temperingRevOpt`, `Papers.«arxiv-2501.16506».temperingRevOpt_pos`,
  `Papers.«arxiv-2501.16506».isMaxOn_temperingRevEff`,
  `Papers.«arxiv-2501.16506».isStrictMaxOn_temperingRevEff`: unique optimal scaling and certified
  numerical enclosures for reversible tempering.
- `Papers.«arxiv-2501.16506».existsUnique_temperingNonrevOpt`,
  `Papers.«arxiv-2501.16506».temperingNonrevOpt`,
  `Papers.«arxiv-2501.16506».temperingNonrevOpt_pos`,
  `Papers.«arxiv-2501.16506».isMaxOn_temperingNonrevEff`,
  `Papers.«arxiv-2501.16506».isStrictMaxOn_temperingNonrevEff`: unique optimal scaling and
  certified numerical enclosures for non-reversible tempering.
- `Papers.«arxiv-2501.16506».temperingOptEffRatio_eq_const`,
  `Papers.«arxiv-2501.16506».temperingOptEffRatio_bounds`: scale-invariance and 42% optimal
  efficiency speed-up ratio.
- `Papers.«arxiv-2501.16506».strictAntiOn_temperingAcc`,
  `Papers.«arxiv-2501.16506».tendsto_temperingAcc_nhdsGT_zero`,
  `Papers.«arxiv-2501.16506».temperingEffRatio_eq`,
  `Papers.«arxiv-2501.16506».tendsto_temperingEffRatio_nhdsGT_zero`: small-spacing acceptance limit
  and unbounded efficiency ratio as $\ell \searrow 0$.

## Source correspondence

- `nonrevtemp.tex`, Section 4 (`\label{sec-temper}`, lines
  439–749):
  - Lines 445–485: `stdNormalCdf`, `stdNormalInvCdf`, `temperingAcc`, `temperingRevA`,
    `temperingRevB`, `temperingRevC`, `temperingNonrevA`, `temperingNonrevB`, `temperingNonrevC`,
    `temperingEff`, `temperingRevEff`, `temperingNonrevEff`, `temperingAcc_pos`,
    `temperingAcc_lt_one`, `temperingRevEff_eq`, `temperingNonrevEff_eq`.
  - Theorem 4 (`\label{curvethm}`, lines 487–499): `temperingRevEff_eq_of_acc`,
    `temperingNonrevEff_eq_of_acc`.
  - Theorem 5 (`\label{optthm}`, lines 551–572):
    - Part (i): `existsUnique_temperingRevOpt`, `temperingRevOpt`, `temperingRevOpt_pos`,
      `isMaxOn_temperingRevEff`, `isStrictMaxOn_temperingRevEff`,
      `mul_temperingRevOpt_mem_Ioo`, `abs_mul_temperingRevOpt_sub_lt`,
      `abs_temperingRevA_temperingRevOpt_sub_lt`, `abs_temperingAcc_temperingRevOpt_sub_lt`,
      `sq_mul_temperingRevEff_temperingRevOpt_mem_Ioo`,
      `abs_sq_mul_temperingRevEff_temperingRevOpt_sub_lt`.
    - Part (ii): `existsUnique_temperingNonrevOpt`, `temperingNonrevOpt`,
      `temperingNonrevOpt_pos`, `isMaxOn_temperingNonrevEff`,
      `isStrictMaxOn_temperingNonrevEff`, `mul_temperingNonrevOpt_mem_Ioo`,
      `abs_mul_temperingNonrevOpt_sub_lt`, `abs_temperingAcc_temperingNonrevOpt_sub_lt`,
      `sq_mul_temperingNonrevEff_temperingNonrevOpt_mem_Ioo`,
      `abs_sq_mul_temperingNonrevEff_temperingNonrevOpt_sub_lt`.
  - Corollary 6 (`\label{corfortytwo}`, lines 677–682): `temperingOptEffRatio_eq_const`,
    `temperingOptEffRatio_bounds`.
  - Corollary 7 (`\label{infcor}`, lines 696–703): `strictAntiOn_temperingAcc`,
    `tendsto_temperingAcc_nhdsGT_zero`, `temperingEffRatio_eq`,
    `tendsto_temperingEffRatio_nhdsGT_zero`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology NNReal

namespace Papers.arxiv_2501_16506

/-! ### Acceptance rates and tempering efficiency curves -/

/-- Standard normal cumulative distribution function $\Phi(z)$. -/
def stdNormalCdf (z : ℝ) : ℝ :=
  ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) z

/-- Defining formula for `stdNormalCdf`. -/
theorem stdNormalCdf_def :
    stdNormalCdf = fun z : ℝ ↦ ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) z := by
  rfl

/-- Pointwise evaluation of `stdNormalCdf`. -/
@[simp, grind =]
theorem stdNormalCdf_apply (z : ℝ) :
    stdNormalCdf z = ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) z := by
  rfl

/-- Standard normal inverse cumulative distribution function $\Phi^{-1}(p)$. -/
def stdNormalInvCdf (p : ℝ) : ℝ :=
  ProbabilityTheory.stdNormalQuantile p

/-- Defining formula for `stdNormalInvCdf`. -/
theorem stdNormalInvCdf_def :
    stdNormalInvCdf = fun p : ℝ ↦ ProbabilityTheory.stdNormalQuantile p := by
  rfl

/-- Pointwise evaluation of `stdNormalInvCdf`. -/
@[simp, grind =]
theorem stdNormalInvCdf_apply (p : ℝ) :
    stdNormalInvCdf p = ProbabilityTheory.stdNormalQuantile p := by
  rfl

/-- Asymptotic tempering proposal acceptance rate
$\mathrm{acc}(\ell) = 2\,\Phi(-c\,\ell / 2)$. -/
def temperingAcc (c ℓ : ℝ) : ℝ :=
  2 * stdNormalCdf (-c * ℓ / 2)

/-- Defining formula for `temperingAcc`. -/
theorem temperingAcc_def (c ℓ : ℝ) :
    temperingAcc c ℓ = 2 * stdNormalCdf (-c * ℓ / 2) := by
  rfl

/-- Pointwise evaluation of `temperingAcc`. -/
@[simp, grind =]
theorem temperingAcc_apply (c ℓ : ℝ) :
    temperingAcc c ℓ = 2 * stdNormalCdf (-c * ℓ / 2) := by
  rfl

/-- Forward temperature-step probability $\mathcal{A}(\ell) = \Phi(-c\,\ell / 2)$ for reversible
tempering. -/
def temperingRevA (c ℓ : ℝ) : ℝ :=
  stdNormalCdf (-c * ℓ / 2)

/-- Defining formula for `temperingRevA`. -/
theorem temperingRevA_def (c ℓ : ℝ) :
    temperingRevA c ℓ = stdNormalCdf (-c * ℓ / 2) := by
  rfl

/-- Pointwise evaluation of `temperingRevA`. -/
@[simp, grind =]
theorem temperingRevA_apply (c ℓ : ℝ) :
    temperingRevA c ℓ = stdNormalCdf (-c * ℓ / 2) := by
  rfl

/-- Backward temperature-step probability $\mathcal{B}(\ell) = \Phi(-c\,\ell / 2)$ for reversible
tempering. -/
def temperingRevB (c ℓ : ℝ) : ℝ :=
  stdNormalCdf (-c * ℓ / 2)

/-- Defining formula for `temperingRevB`. -/
theorem temperingRevB_def (c ℓ : ℝ) :
    temperingRevB c ℓ = stdNormalCdf (-c * ℓ / 2) := by
  rfl

/-- Pointwise evaluation of `temperingRevB`. -/
@[simp, grind =]
theorem temperingRevB_apply (c ℓ : ℝ) :
    temperingRevB c ℓ = stdNormalCdf (-c * ℓ / 2) := by
  rfl

/-- Rejection probability $\mathcal{C}(\ell) = 1 - 2\,\Phi(-c\,\ell / 2)$ for reversible
tempering. -/
def temperingRevC (c ℓ : ℝ) : ℝ :=
  1 - 2 * stdNormalCdf (-c * ℓ / 2)

/-- Defining formula for `temperingRevC`. -/
theorem temperingRevC_def (c ℓ : ℝ) :
    temperingRevC c ℓ = 1 - 2 * stdNormalCdf (-c * ℓ / 2) := by
  rfl

/-- Pointwise evaluation of `temperingRevC`. -/
@[simp, grind =]
theorem temperingRevC_apply (c ℓ : ℝ) :
    temperingRevC c ℓ = 1 - 2 * stdNormalCdf (-c * ℓ / 2) := by
  rfl

/-- Forward temperature-step probability $\mathcal{A}(\ell) = 2\,\Phi(-c\,\ell / 2)$ for
non-reversible momentum tempering. -/
def temperingNonrevA (c ℓ : ℝ) : ℝ :=
  2 * stdNormalCdf (-c * ℓ / 2)

/-- Defining formula for `temperingNonrevA`. -/
theorem temperingNonrevA_def (c ℓ : ℝ) :
    temperingNonrevA c ℓ = 2 * stdNormalCdf (-c * ℓ / 2) := by
  rfl

/-- Pointwise evaluation of `temperingNonrevA`. -/
@[simp, grind =]
theorem temperingNonrevA_apply (c ℓ : ℝ) :
    temperingNonrevA c ℓ = 2 * stdNormalCdf (-c * ℓ / 2) := by
  rfl

/-- Backward temperature-step probability $\mathcal{B}(\ell) = 0$ for non-reversible momentum
tempering. -/
def temperingNonrevB : ℝ → ℝ → ℝ :=
  fun _ _ ↦ 0

/-- Defining formula for `temperingNonrevB`. -/
theorem temperingNonrevB_def (c ℓ : ℝ) :
    temperingNonrevB c ℓ = 0 := by
  rfl

/-- Pointwise evaluation of `temperingNonrevB`. -/
@[simp, grind =]
theorem temperingNonrevB_apply (c ℓ : ℝ) :
    temperingNonrevB c ℓ = 0 := by
  rfl

/-- Momentum-reversal probability $\mathcal{C}(\ell) = 1 - 2\,\Phi(-c\,\ell / 2)$ for
non-reversible momentum tempering. -/
def temperingNonrevC (c ℓ : ℝ) : ℝ :=
  1 - 2 * stdNormalCdf (-c * ℓ / 2)

/-- Defining formula for `temperingNonrevC`. -/
theorem temperingNonrevC_def (c ℓ : ℝ) :
    temperingNonrevC c ℓ = 1 - 2 * stdNormalCdf (-c * ℓ / 2) := by
  rfl

/-- Pointwise evaluation of `temperingNonrevC`. -/
@[simp, grind =]
theorem temperingNonrevC_apply (c ℓ : ℝ) :
    temperingNonrevC c ℓ = 1 - 2 * stdNormalCdf (-c * ℓ / 2) := by
  rfl

/-- Rescaled diffusion efficiency function
$\mathrm{eff}(\ell) = \ell^2 \left(\frac{(\mathcal{A}(\ell) - \mathcal{B}(\ell))^2}
{\mathcal{C}(\ell)} + \mathcal{A}(\ell) + \mathcal{B}(\ell)\right)$. -/
def temperingEff (A B C : ℝ → ℝ) (ℓ : ℝ) : ℝ :=
  ℓ ^ 2 * ((A ℓ - B ℓ) ^ 2 / C ℓ + (A ℓ + B ℓ))

/-- Defining formula for `temperingEff`. -/
theorem temperingEff_def (A B C : ℝ → ℝ) (ℓ : ℝ) :
    temperingEff A B C ℓ = ℓ ^ 2 * ((A ℓ - B ℓ) ^ 2 / C ℓ + (A ℓ + B ℓ)) := by
  rfl

/-- Pointwise evaluation of `temperingEff`. -/
@[simp, grind =]
theorem temperingEff_apply (A B C : ℝ → ℝ) (ℓ : ℝ) :
    temperingEff A B C ℓ = ℓ ^ 2 * ((A ℓ - B ℓ) ^ 2 / C ℓ + (A ℓ + B ℓ)) := by
  rfl

/-- Diffusion efficiency curve $\mathrm{eff}(\ell)$ for reversible tempering. -/
def temperingRevEff (c ℓ : ℝ) : ℝ :=
  temperingEff (temperingRevA c) (temperingRevB c) (temperingRevC c) ℓ

/-- Defining formula for `temperingRevEff`. -/
theorem temperingRevEff_def (c ℓ : ℝ) :
    temperingRevEff c ℓ =
      temperingEff (temperingRevA c) (temperingRevB c) (temperingRevC c) ℓ := by
  rfl

/-- Pointwise evaluation of `temperingRevEff`. -/
@[simp, grind =]
theorem temperingRevEff_apply (c ℓ : ℝ) :
    temperingRevEff c ℓ =
      temperingEff (temperingRevA c) (temperingRevB c) (temperingRevC c) ℓ := by
  rfl

/-- Diffusion efficiency curve $\mathrm{eff}(\ell)$ for non-reversible momentum tempering. -/
def temperingNonrevEff (c ℓ : ℝ) : ℝ :=
  temperingEff (temperingNonrevA c) (temperingNonrevB c) (temperingNonrevC c) ℓ

/-- Defining formula for `temperingNonrevEff`. -/
theorem temperingNonrevEff_def (c ℓ : ℝ) :
    temperingNonrevEff c ℓ =
      temperingEff (temperingNonrevA c) (temperingNonrevB c) (temperingNonrevC c) ℓ := by
  rfl

/-- Pointwise evaluation of `temperingNonrevEff`. -/
@[simp, grind =]
theorem temperingNonrevEff_apply (c ℓ : ℝ) :
    temperingNonrevEff c ℓ =
      temperingEff (temperingNonrevA c) (temperingNonrevB c) (temperingNonrevC c) ℓ := by
  rfl

/-- The asymptotic tempering acceptance rate is strictly positive for all $c, \ell \in \mathbb{R}$.
-/
theorem temperingAcc_pos (c ℓ : ℝ) : 0 < temperingAcc c ℓ := by
  rw [temperingAcc_apply, stdNormalCdf_apply]
  exact mul_pos two_pos (TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero _)

/-- For $c > 0$ and $\ell > 0$, the asymptotic tempering acceptance rate is strictly less than $1$.
-/
theorem temperingAcc_lt_one {c ℓ : ℝ} (hc : 0 < c) (hℓ : 0 < ℓ) : temperingAcc c ℓ < 1 := by
  rw [temperingAcc_apply, stdNormalCdf_apply]
  have hneg : -c * ℓ / 2 < 0 := by nlinarith
  have hlt : ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) (-c * ℓ / 2) <
      ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) 0 :=
    TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero hneg
  rw [TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero] at hlt
  linarith

/-- Simplified closed form $\mathrm{eff}(\ell) = 2\,\ell^2\,\Phi(-c\,\ell / 2)$ for reversible
tempering. -/
theorem temperingRevEff_eq (c ℓ : ℝ) :
    temperingRevEff c ℓ = 2 * ℓ ^ 2 * stdNormalCdf (-c * ℓ / 2) := by
  rw [temperingRevEff_apply, temperingEff_apply, temperingRevA_apply, temperingRevB_apply]
  ring

/-- Simplified closed form
$\mathrm{eff}(\ell) = \frac{\ell^2 \cdot 2\,\Phi(-c\,\ell / 2)}{1 - 2\,\Phi(-c\,\ell / 2)}$
for non-reversible momentum tempering when $c > 0$ and $\ell > 0$. -/
theorem temperingNonrevEff_eq {c ℓ : ℝ} (hc : 0 < c) (hℓ : 0 < ℓ) :
    temperingNonrevEff c ℓ =
      ℓ ^ 2 * (2 * stdNormalCdf (-c * ℓ / 2)) / (1 - 2 * stdNormalCdf (-c * ℓ / 2)) := by
  have hden : 1 - 2 * stdNormalCdf (-c * ℓ / 2) ≠ 0 := by
    have hlt := temperingAcc_lt_one hc hℓ
    rw [temperingAcc_apply] at hlt
    linarith
  rw [temperingNonrevEff_apply, temperingEff_apply, temperingNonrevA_apply,
    temperingNonrevB_apply, temperingNonrevC_apply]
  set a := stdNormalCdf (-c * ℓ / 2)
  have hden' : 1 - 2 * a ≠ 0 := hden
  field_simp [hden']
  ring

/-! ### Efficiency curves as functions of the acceptance rate -/

/-- For $c > 0$ and $\ell > 0$, reversible tempering efficiency is expressed in terms of
$\mathrm{acc}(\ell)$ by
$\mathrm{eff}(\ell) = \mathrm{acc}(\ell)\,\frac{4}{c^2}\,[\Phi^{-1}(\mathrm{acc}(\ell) / 2)]^2$. -/
theorem temperingRevEff_eq_of_acc {c ℓ : ℝ} (hc : 0 < c) (hℓ : 0 < ℓ) :
    temperingRevEff c ℓ =
      temperingAcc c ℓ * (4 / c ^ 2) * (stdNormalInvCdf (temperingAcc c ℓ / 2)) ^ 2 := by
  have hpos : 0 < temperingAcc c ℓ / 2 := half_pos (temperingAcc_pos c ℓ)
  have hlt : temperingAcc c ℓ / 2 < 1 := by linarith [temperingAcc_lt_one hc hℓ]
  have hcdf : ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1)
      (stdNormalInvCdf (temperingAcc c ℓ / 2)) =
      ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) (-c * ℓ / 2) := by
    rw [stdNormalInvCdf_apply, ProbabilityTheory.cdf_gaussianReal_stdNormalQuantile hpos hlt,
      temperingAcc_apply, stdNormalCdf_apply]
    ring
  have hinv : stdNormalInvCdf (temperingAcc c ℓ / 2) = -c * ℓ / 2 :=
    (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).injective hcdf
  rw [temperingRevEff_eq, hinv, temperingAcc_apply]
  have hc_ne : c ≠ 0 := hc.ne'
  field_simp [hc_ne]
  ring

/-- For $c > 0$ and $\ell > 0$, non-reversible tempering efficiency is expressed in terms of
$\mathrm{acc}(\ell)$ by
$\mathrm{eff}(\ell) = \frac{\mathrm{acc}(\ell)}{1 - \mathrm{acc}(\ell)}\,\frac{4}{c^2}\,
[\Phi^{-1}(\mathrm{acc}(\ell) / 2)]^2$. -/
theorem temperingNonrevEff_eq_of_acc {c ℓ : ℝ} (hc : 0 < c) (hℓ : 0 < ℓ) :
    temperingNonrevEff c ℓ =
      (temperingAcc c ℓ / (1 - temperingAcc c ℓ)) * (4 / c ^ 2) *
        (stdNormalInvCdf (temperingAcc c ℓ / 2)) ^ 2 := by
  have hinv : stdNormalInvCdf (temperingAcc c ℓ / 2) = -c * ℓ / 2 := by
    rw [stdNormalInvCdf_apply, temperingAcc_apply, stdNormalCdf_apply,
      show 2 * ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) (-c * ℓ / 2) / 2 =
        ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) (-c * ℓ / 2) by ring]
    exact ProbabilityTheory.stdNormalQuantile_cdf_gaussianReal (-c * ℓ / 2)
  have hden : 1 - temperingAcc c ℓ ≠ 0 := sub_ne_zero.mpr (temperingAcc_lt_one hc hℓ).ne'
  have hc_ne : c ≠ 0 := hc.ne'
  rw [temperingNonrevEff_eq hc hℓ, hinv, temperingAcc_apply]
  rw [temperingAcc_apply] at hden
  field_simp [hc_ne, hden]
  ring

/-! ### Taylor enclosures for standard normal tails and densities -/

private lemma expNegTaylorPoly_ten (t : ℝ) :
    Real.expNegTaylorPoly 10 t =
      1 - t + t ^ 2 / 2 - t ^ 3 / 6 + t ^ 4 / 24 - t ^ 5 / 120 +
        t ^ 6 / 720 - t ^ 7 / 5040 + t ^ 8 / 40320 - t ^ 9 / 362880 := by
  simp only [Real.expNegTaylorPoly_succ, Real.expNegTaylorPoly_zero]
  norm_num
  ring

private lemma expNegTaylorPoly_eleven (t : ℝ) :
    Real.expNegTaylorPoly 11 t =
      1 - t + t ^ 2 / 2 - t ^ 3 / 6 + t ^ 4 / 24 - t ^ 5 / 120 +
        t ^ 6 / 720 - t ^ 7 / 5040 + t ^ 8 / 40320 - t ^ 9 / 362880 +
        t ^ 10 / 3628800 := by
  rw [Real.expNegTaylorPoly_succ, expNegTaylorPoly_ten]
  ring

private lemma gaussianTailTaylorPoly_ten (x : ℝ) :
    Real.gaussianTailTaylorPoly 10 x =
      x - x ^ 3 / 6 + x ^ 5 / 40 - x ^ 7 / 336 + x ^ 9 / 3456 -
        x ^ 11 / 42240 + x ^ 13 / 599040 - x ^ 15 / 9676800 +
        x ^ 17 / 175472640 - x ^ 19 / 3530096640 := by
  simp only [Real.gaussianTailTaylorPoly_succ, Real.gaussianTailTaylorPoly_zero]
  norm_num
  ring

private lemma gaussianTailTaylorPoly_eleven (x : ℝ) :
    Real.gaussianTailTaylorPoly 11 x =
      x - x ^ 3 / 6 + x ^ 5 / 40 - x ^ 7 / 336 + x ^ 9 / 3456 -
        x ^ 11 / 42240 + x ^ 13 / 599040 - x ^ 15 / 9676800 +
        x ^ 17 / 175472640 - x ^ 19 / 3530096640 + x ^ 21 / 78033715200 := by
  rw [Real.gaussianTailTaylorPoly_succ, gaussianTailTaylorPoly_ten]
  ring

private lemma stdNormalCdf_neg_eq_half_sub (x : ℝ) :
    stdNormalCdf (-x) =
      1 / 2 - (Real.sqrt (2 * Real.pi))⁻¹ * ∫ u in (0 : ℝ)..x, Real.exp (-u ^ 2 / 2) := by
  rw [stdNormalCdf_apply, ← ProbabilityTheory.gaussianQ_eq_cdf_neg,
    ProbabilityTheory.gaussianQ_eq_half_sub_intervalIntegral]

private lemma stdNormalCdf_neg_le (m : ℕ) {x : ℝ} (hx : 0 ≤ x)
    (hpoly : 0 ≤ Real.gaussianTailTaylorPoly (2 * m) x) :
    stdNormalCdf (-x) ≤ 1 / 2 - 0.3989422804 * Real.gaussianTailTaylorPoly (2 * m) x := by
  rw [stdNormalCdf_neg_eq_half_sub]
  have hmul :
      0.3989422804 * Real.gaussianTailTaylorPoly (2 * m) x ≤
        (Real.sqrt (2 * Real.pi))⁻¹ * ∫ u in (0 : ℝ)..x, Real.exp (-u ^ 2 / 2) :=
    mul_le_mul Real.inv_sqrt_two_pi_gt.le (Real.gaussianTailTaylorPoly_even_le_integral m hx)
      hpoly (by positivity)
  linarith

private lemma le_stdNormalCdf_neg (m : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    1 / 2 - 0.3989422805 * Real.gaussianTailTaylorPoly (2 * m + 1) x ≤ stdNormalCdf (-x) := by
  rw [stdNormalCdf_neg_eq_half_sub]
  have hint_nonneg : 0 ≤ ∫ u in (0 : ℝ)..x, Real.exp (-u ^ 2 / 2) :=
    intervalIntegral.integral_nonneg hx fun _ _ ↦ (Real.exp_pos _).le
  have hmul :
      (Real.sqrt (2 * Real.pi))⁻¹ * ∫ u in (0 : ℝ)..x, Real.exp (-u ^ 2 / 2) ≤
        0.3989422805 * Real.gaussianTailTaylorPoly (2 * m + 1) x :=
    mul_le_mul Real.inv_sqrt_two_pi_lt.le (Real.integral_le_gaussianTailTaylorPoly_odd m hx)
      hint_nonneg (by positivity)
  linarith

private lemma le_gaussianPDFReal_zero_one (m : ℕ) (x : ℝ)
    (hpoly : 0 ≤ Real.expNegTaylorPoly (2 * m) (x ^ 2 / 2)) :
    0.3989422804 * Real.expNegTaylorPoly (2 * m) (x ^ 2 / 2) ≤
      ProbabilityTheory.gaussianPDFReal 0 1 x := by
  rw [TauCeti.Probability.gaussianPDFReal_zero_one]
  exact mul_le_mul Real.inv_sqrt_two_pi_gt.le
    (Real.expNegTaylorPoly_even_le_exp_neg m (by positivity)) hpoly (by positivity)

private lemma gaussianPDFReal_zero_one_le (m : ℕ) (x : ℝ) :
    ProbabilityTheory.gaussianPDFReal 0 1 x ≤
      0.3989422805 * Real.expNegTaylorPoly (2 * m + 1) (x ^ 2 / 2) := by
  rw [TauCeti.Probability.gaussianPDFReal_zero_one]
  exact mul_le_mul Real.inv_sqrt_two_pi_lt.le
    (Real.exp_neg_le_expNegTaylorPoly_odd m (by positivity)) (Real.exp_pos _).le (by positivity)

/-! ### Reversible optimal scaling -/

private lemma powerGaussianTail_two_eq (s : ℝ) :
    ProbabilityTheory.powerGaussianTail 2 s = s ^ 2 * stdNormalCdf (-s) := by
  rw [ProbabilityTheory.powerGaussianTail_apply, Real.rpow_two, stdNormalCdf_apply]

private lemma temperingRevEff_eq_scaled {c : ℝ} (hc : 0 < c) (ℓ : ℝ) :
    temperingRevEff c ℓ =
      (8 / c ^ 2) * ProbabilityTheory.powerGaussianTail 2 (c * ℓ / 2) := by
  rw [temperingRevEff_eq, powerGaussianTail_two_eq]
  have hc_ne : c ≠ 0 := hc.ne'
  field_simp [hc_ne]
  ring

private lemma existsUnique_revScaledRoot :
    ∃! s : ℝ, 0 < s ∧
      2 * stdNormalCdf (-s) = s * ProbabilityTheory.gaussianPDFReal 0 1 s := by
  simpa only [stdNormalCdf_apply] using
    ProbabilityTheory.existsUnique_powerGaussianTail_root (α := 2) zero_lt_two

/-- For every $c > 0$, there is a unique $\ell_* \in (0, \infty)$ maximizing the reversible
tempering efficiency function $\mathrm{eff}(\ell)$. -/
theorem existsUnique_temperingRevOpt {c : ℝ} (hc : 0 < c) :
    ∃! ℓ_star ∈ Set.Ioi (0 : ℝ), IsMaxOn (temperingRevEff c) (Set.Ioi 0) ℓ_star := by
  obtain ⟨s_star, ⟨hs_pos, hs_root⟩, _hs_uniq⟩ := existsUnique_revScaledRoot
  have hs_root' :
      (2 : ℝ) * ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) (-s_star) =
        s_star * ProbabilityTheory.gaussianPDFReal 0 1 s_star := by
    simpa only [stdNormalCdf_apply] using hs_root
  refine ⟨2 * s_star / c, ⟨Set.mem_Ioi.mpr (div_pos (mul_pos two_pos hs_pos) hc),
      fun ℓ hℓ ↦ ?_⟩, fun ℓ ⟨hℓ, hmax⟩ ↦ ?_⟩
  · have hℓ_pos : 0 < ℓ := Set.mem_Ioi.mp hℓ
    change temperingRevEff c ℓ ≤ temperingRevEff c (2 * s_star / c)
    rw [temperingRevEff_eq_scaled hc ℓ, temperingRevEff_eq_scaled hc (2 * s_star / c)]
    have hmul : c * (2 * s_star / c) / 2 = s_star := by field_simp [hc.ne']
    rw [hmul]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rcases eq_or_ne (c * ℓ / 2) s_star with heq | hne
    · rw [heq]
    · exact (ProbabilityTheory.isStrictMaxOn_powerGaussianTail hs_pos hs_root'
        (c * ℓ / 2) (half_pos (mul_pos hc hℓ_pos)) hne).le
  · have hℓ_pos : 0 < ℓ := Set.mem_Ioi.mp hℓ
    by_contra hne
    have hs_ne : c * ℓ / 2 ≠ s_star := fun heq ↦ hne (by
      have h1 : c * ℓ = 2 * s_star := by linarith
      field_simp [hc.ne']
      linarith)
    have hlt_tail := ProbabilityTheory.isStrictMaxOn_powerGaussianTail hs_pos hs_root'
      (c * ℓ / 2) (half_pos (mul_pos hc hℓ_pos)) hs_ne
    have hlt_eff : temperingRevEff c ℓ < temperingRevEff c (2 * s_star / c) := by
      rw [temperingRevEff_eq_scaled hc ℓ, temperingRevEff_eq_scaled hc (2 * s_star / c),
        show c * (2 * s_star / c) / 2 = s_star by field_simp [hc.ne']]
      exact mul_lt_mul_of_pos_left hlt_tail (div_pos (by norm_num) (sq_pos_of_pos hc))
    have hle_eff : temperingRevEff c (2 * s_star / c) ≤ temperingRevEff c ℓ :=
      hmax (Set.mem_Ioi.mpr (div_pos (mul_pos two_pos hs_pos) hc))
    linarith

/-- Optimal scaling parameter $\ell_* = \ell_*(c)$ maximizing the reversible tempering efficiency
function. -/
def temperingRevOpt (c : ℝ) : ℝ :=
  2 * Classical.choose
    (ProbabilityTheory.existsUnique_powerGaussianTail_root (α := 2) zero_lt_two).exists / c

private lemma revScaledOpt_spec :
    0 < Classical.choose
      (ProbabilityTheory.existsUnique_powerGaussianTail_root (α := 2) zero_lt_two).exists ∧
    2 * stdNormalCdf (-Classical.choose
      (ProbabilityTheory.existsUnique_powerGaussianTail_root (α := 2) zero_lt_two).exists) =
    Classical.choose
      (ProbabilityTheory.existsUnique_powerGaussianTail_root (α := 2) zero_lt_two).exists *
      ProbabilityTheory.gaussianPDFReal 0 1 (Classical.choose
        (ProbabilityTheory.existsUnique_powerGaussianTail_root (α := 2) zero_lt_two).exists) :=
  Classical.choose_spec
    (ProbabilityTheory.existsUnique_powerGaussianTail_root (α := 2) zero_lt_two).exists

/-- For $c > 0$, the optimal reversible scaling $\ell_*(c)$ is strictly positive. -/
theorem temperingRevOpt_pos {c : ℝ} (hc : 0 < c) : 0 < temperingRevOpt c := by
  rw [temperingRevOpt]
  exact div_pos (mul_pos two_pos revScaledOpt_spec.1) hc

/-- For $c > 0$, $\ell_*(c)$ maximizes `temperingRevEff c` on $(0, \infty)$. -/
theorem isMaxOn_temperingRevEff {c : ℝ} (hc : 0 < c) :
    IsMaxOn (temperingRevEff c) (Set.Ioi 0) (temperingRevOpt c) := by
  intro ℓ hℓ
  have hℓ_pos : 0 < ℓ := Set.mem_Ioi.mp hℓ
  change temperingRevEff c ℓ ≤ temperingRevEff c (temperingRevOpt c)
  rw [temperingRevEff_eq_scaled hc ℓ, temperingRevEff_eq_scaled hc (temperingRevOpt c)]
  have hmul : c * temperingRevOpt c / 2 = Classical.choose
      (ProbabilityTheory.existsUnique_powerGaussianTail_root (α := 2) zero_lt_two).exists := by
    rw [temperingRevOpt]
    field_simp [hc.ne']
  rw [hmul]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rcases eq_or_ne (c * ℓ / 2) (Classical.choose
      (ProbabilityTheory.existsUnique_powerGaussianTail_root (α := 2) zero_lt_two).exists) with
    heq | hne
  · rw [heq]
  · exact (ProbabilityTheory.isStrictMaxOn_powerGaussianTail revScaledOpt_spec.1
      revScaledOpt_spec.2 (c * ℓ / 2) (half_pos (mul_pos hc hℓ_pos)) hne).le

/-- For $c > 0$, $\ell_*(c)$ is the strict global maximizer of `temperingRevEff c` on
$(0, \infty)$. -/
theorem isStrictMaxOn_temperingRevEff {c : ℝ} (hc : 0 < c) :
    ∀ ℓ > 0, ℓ ≠ temperingRevOpt c →
      temperingRevEff c ℓ < temperingRevEff c (temperingRevOpt c) := by
  intro ℓ hℓ hne
  rw [temperingRevEff_eq_scaled hc ℓ, temperingRevEff_eq_scaled hc (temperingRevOpt c)]
  have hmul : c * temperingRevOpt c / 2 = Classical.choose
      (ProbabilityTheory.existsUnique_powerGaussianTail_root (α := 2) zero_lt_two).exists := by
    rw [temperingRevOpt]
    field_simp [hc.ne']
  rw [hmul]
  have hs_ne : c * ℓ / 2 ≠ Classical.choose
      (ProbabilityTheory.existsUnique_powerGaussianTail_root (α := 2) zero_lt_two).exists := by
    intro heq
    apply hne
    rw [temperingRevOpt]
    field_simp [hc.ne']
    linarith
  exact mul_lt_mul_of_pos_left
    (ProbabilityTheory.isStrictMaxOn_powerGaussianTail revScaledOpt_spec.1
      revScaledOpt_spec.2 (c * ℓ / 2) (half_pos (mul_pos hc hℓ)) hs_ne)
    (div_pos (by norm_num) (sq_pos_of_pos hc))

private lemma revScaledOpt_mem_Ioo :
    Classical.choose
      (ProbabilityTheory.existsUnique_powerGaussianTail_root (α := 2) zero_lt_two).exists ∈
      Set.Ioo (11905 / 10000 : ℝ) (11907 / 10000) := by
  set s := Classical.choose
    (ProbabilityTheory.existsUnique_powerGaussianTail_root (α := 2) zero_lt_two).exists
  have hs_pos : 0 < s := revScaledOpt_spec.1
  have hs_root : 2 * ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) (-s) =
      s * ProbabilityTheory.gaussianPDFReal 0 1 s := revScaledOpt_spec.2
  have hmono : StrictMonoOn (fun x : ℝ ↦ x / ProbabilityTheory.millsRatio x) (Set.Ici 0) := by
    intro x hx y _ hxy
    exact (div_lt_div_of_pos_right hxy (ProbabilityTheory.millsRatio_pos x)).trans
      (div_lt_div_of_pos_left (lt_of_le_of_lt hx hxy) (ProbabilityTheory.millsRatio_pos y)
        (ProbabilityTheory.strictAnti_millsRatio hxy))
  have hs_div : s / ProbabilityTheory.millsRatio s = 2 := by
    rw [ProbabilityTheory.millsRatio_def, div_div_eq_mul_div,
      div_eq_iff (ProbabilityTheory.gaussianQ_ne_zero s), ProbabilityTheory.gaussianQ_eq_cdf_neg]
    linarith
  have h_lo_ineq :
      (11905 / 10000 : ℝ) * ProbabilityTheory.gaussianPDFReal 0 1 (11905 / 10000) <
        2 * stdNormalCdf (-(11905 / 10000 : ℝ)) := by
    have hpdf := gaussianPDFReal_zero_one_le 5 (11905 / 10000)
    have hcdf := le_stdNormalCdf_neg 5 (by norm_num : (0 : ℝ) ≤ 11905 / 10000)
    rw [expNegTaylorPoly_eleven] at hpdf
    rw [gaussianTailTaylorPoly_eleven] at hcdf
    norm_num at hpdf hcdf
    rw [stdNormalCdf_apply]
    linarith
  have h_hi_ineq :
      2 * stdNormalCdf (-(11907 / 10000 : ℝ)) <
        (11907 / 10000 : ℝ) * ProbabilityTheory.gaussianPDFReal 0 1 (11907 / 10000) := by
    have hpdf := le_gaussianPDFReal_zero_one 5 (11907 / 10000) (by
      rw [expNegTaylorPoly_ten]; norm_num)
    have hcdf := stdNormalCdf_neg_le 5 (by norm_num : (0 : ℝ) ≤ 11907 / 10000) (by
      rw [gaussianTailTaylorPoly_ten]; norm_num)
    rw [expNegTaylorPoly_ten] at hpdf
    rw [gaussianTailTaylorPoly_ten] at hcdf
    norm_num at hpdf hcdf
    rw [stdNormalCdf_apply]
    linarith
  have h_lo_div : (11905 / 10000 : ℝ) / ProbabilityTheory.millsRatio (11905 / 10000) < 2 := by
    rw [ProbabilityTheory.millsRatio_def, div_div_eq_mul_div,
      div_lt_iff₀ (ProbabilityTheory.gaussianQ_pos _)]
    rw [stdNormalCdf_apply, ← ProbabilityTheory.gaussianQ_eq_cdf_neg] at h_lo_ineq
    exact h_lo_ineq
  have h_hi_div : 2 < (11907 / 10000 : ℝ) / ProbabilityTheory.millsRatio (11907 / 10000) := by
    rw [ProbabilityTheory.millsRatio_def, div_div_eq_mul_div,
      lt_div_iff₀ (ProbabilityTheory.gaussianQ_pos _)]
    rw [stdNormalCdf_apply, ← ProbabilityTheory.gaussianQ_eq_cdf_neg] at h_hi_ineq
    exact h_hi_ineq
  refine ⟨?_, ?_⟩
  · by_contra hle
    push Not at hle
    have h1 := hmono.monotoneOn hs_pos.le (by norm_num) hle
    linarith
  · by_contra hle
    push Not at hle
    have h1 := hmono.monotoneOn (by norm_num) hs_pos.le hle
    linarith

/-- For $c > 0$, $c\,\ell_*(c) \in (2.381, 2.3814)$. -/
theorem mul_temperingRevOpt_mem_Ioo {c : ℝ} (hc : 0 < c) :
    c * temperingRevOpt c ∈ Set.Ioo (2381 / 1000 : ℝ) (23814 / 10000) := by
  have hmul : c * temperingRevOpt c = 2 * Classical.choose
      (ProbabilityTheory.existsUnique_powerGaussianTail_root (α := 2) zero_lt_two).exists := by
    rw [temperingRevOpt]
    field_simp [hc.ne']
  rw [hmul]
  obtain ⟨hlo, hhi⟩ := revScaledOpt_mem_Ioo
  exact ⟨by linarith, by linarith⟩

/-- For $c > 0$, $|c\,\ell_*(c) - 2.38| < 0.005$. -/
theorem abs_mul_temperingRevOpt_sub_lt {c : ℝ} (hc : 0 < c) :
    |c * temperingRevOpt c - 2.38| < 0.005 := by
  obtain ⟨hlo, hhi⟩ := mul_temperingRevOpt_mem_Ioo hc
  rw [abs_sub_lt_iff]
  constructor <;> linarith

private lemma stdNormalCdf_neg_revScaledOpt_mem_Ioo :
    stdNormalCdf (-Classical.choose
      (ProbabilityTheory.existsUnique_powerGaussianTail_root (α := 2) zero_lt_two).exists) ∈
      Set.Ioo (11688 / 100000 : ℝ) (11693 / 100000) := by
  obtain ⟨hlo, hhi⟩ := revScaledOpt_mem_Ioo
  have h_upper :
      stdNormalCdf (-Classical.choose
        (ProbabilityTheory.existsUnique_powerGaussianTail_root (α := 2) zero_lt_two).exists) <
        11693 / 100000 := by
    have hlt := TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero (neg_lt_neg hlo)
    have hpoly := stdNormalCdf_neg_le 5 (by norm_num : (0 : ℝ) ≤ 11905 / 10000) (by
      rw [gaussianTailTaylorPoly_ten]; norm_num)
    rw [gaussianTailTaylorPoly_ten, stdNormalCdf_apply] at hpoly
    norm_num at hpoly
    rw [stdNormalCdf_apply]
    linarith
  have h_lower :
      (11688 / 100000 : ℝ) < stdNormalCdf (-Classical.choose
        (ProbabilityTheory.existsUnique_powerGaussianTail_root (α := 2) zero_lt_two).exists) := by
    have hlt := TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero (neg_lt_neg hhi)
    have hpoly := le_stdNormalCdf_neg 5 (by norm_num : (0 : ℝ) ≤ 11907 / 10000)
    rw [gaussianTailTaylorPoly_eleven, stdNormalCdf_apply] at hpoly
    norm_num at hpoly
    rw [stdNormalCdf_apply]
    linarith
  exact ⟨h_lower, h_upper⟩

/-- For $c > 0$, $|\mathcal{A}(\ell_*(c)) - 0.117| < 0.0005$. -/
theorem abs_temperingRevA_temperingRevOpt_sub_lt {c : ℝ} (hc : 0 < c) :
    |temperingRevA c (temperingRevOpt c) - 0.117| < 0.0005 := by
  have harg : -c * temperingRevOpt c / 2 = -Classical.choose
      (ProbabilityTheory.existsUnique_powerGaussianTail_root (α := 2) zero_lt_two).exists := by
    rw [temperingRevOpt]
    field_simp [hc.ne']
  rw [temperingRevA_apply, harg]
  obtain ⟨hlo, hhi⟩ := stdNormalCdf_neg_revScaledOpt_mem_Ioo
  rw [abs_sub_lt_iff]
  constructor <;> linarith

/-- For $c > 0$, $|\mathrm{acc}(\ell_*(c)) - 0.234| < 0.0005$. -/
theorem abs_temperingAcc_temperingRevOpt_sub_lt {c : ℝ} (hc : 0 < c) :
    |temperingAcc c (temperingRevOpt c) - 0.234| < 0.0005 := by
  have harg : -c * temperingRevOpt c / 2 = -Classical.choose
      (ProbabilityTheory.existsUnique_powerGaussianTail_root (α := 2) zero_lt_two).exists := by
    rw [temperingRevOpt]
    field_simp [hc.ne']
  rw [temperingAcc_apply, harg]
  obtain ⟨hlo, hhi⟩ := stdNormalCdf_neg_revScaledOpt_mem_Ioo
  rw [abs_sub_lt_iff]
  constructor <;> linarith

/-- For $c > 0$, $c^2\,\mathrm{eff}(\ell_*(c)) \in (1.325, 1.327)$ in the reversible case. -/
theorem sq_mul_temperingRevEff_temperingRevOpt_mem_Ioo {c : ℝ} (hc : 0 < c) :
    c ^ 2 * temperingRevEff c (temperingRevOpt c) ∈ Set.Ioo (1325 / 1000 : ℝ) (1327 / 1000) := by
  set s := Classical.choose
    (ProbabilityTheory.existsUnique_powerGaussianTail_root (α := 2) zero_lt_two).exists
  have heq : c ^ 2 * temperingRevEff c (temperingRevOpt c) = 8 * s ^ 2 * stdNormalCdf (-s) := by
    rw [temperingRevEff_eq, temperingRevOpt]
    field_simp [hc.ne']
    ring
  rw [heq]
  obtain ⟨hs_lo, hs_hi⟩ := revScaledOpt_mem_Ioo
  obtain ⟨hp_lo, hp_hi⟩ := stdNormalCdf_neg_revScaledOpt_mem_Ioo
  have hsq_lo : (11905 / 10000 : ℝ) ^ 2 < s ^ 2 := by nlinarith
  have hsq_hi : s ^ 2 < (11907 / 10000 : ℝ) ^ 2 := by nlinarith
  have h_lower : (1325 / 1000 : ℝ) < 8 * s ^ 2 * stdNormalCdf (-s) := by
    have h1 :
        8 * (11905 / 10000 : ℝ) ^ 2 * (11688 / 100000 : ℝ) < 8 * s ^ 2 * stdNormalCdf (-s) :=
      mul_lt_mul' (mul_lt_mul_of_pos_left hsq_lo (by norm_num)).le hp_lo
        (by norm_num) (by positivity)
    linarith
  have h_upper : 8 * s ^ 2 * stdNormalCdf (-s) < (1327 / 1000 : ℝ) := by
    have h1 :
        8 * s ^ 2 * stdNormalCdf (-s) < 8 * (11907 / 10000 : ℝ) ^ 2 * (11693 / 100000 : ℝ) :=
      mul_lt_mul' (mul_lt_mul_of_pos_left hsq_hi (by norm_num)).le hp_hi
        (TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero _).le (by positivity)
    linarith
  exact ⟨h_lower, h_upper⟩

/-- For $c > 0$, $|c^2\,\mathrm{eff}(\ell_*(c)) - 1.33| < 0.005$ in the reversible case. -/
theorem abs_sq_mul_temperingRevEff_temperingRevOpt_sub_lt {c : ℝ} (hc : 0 < c) :
    |c ^ 2 * temperingRevEff c (temperingRevOpt c) - 1.33| < 0.005 := by
  obtain ⟨hlo, hhi⟩ := sq_mul_temperingRevEff_temperingRevOpt_mem_Ioo hc
  rw [abs_sub_lt_iff]
  constructor <;> linarith

/-! ### Non-reversible optimal scaling -/

private def nonrevScaledEff (s : ℝ) : ℝ :=
  s ^ 2 * stdNormalCdf (-s) / (1 - 2 * stdNormalCdf (-s))

private def nonrevNumer (s : ℝ) : ℝ :=
  2 * stdNormalCdf (-s) * (1 - 2 * stdNormalCdf (-s)) - s * ProbabilityTheory.gaussianPDFReal 0 1 s

private def nonrevKernel (s : ℝ) : ℝ :=
  s ^ 2 + 8 * stdNormalCdf (-s) - 3

private def nonrevKernelDeriv (s : ℝ) : ℝ :=
  2 * s - 8 * ProbabilityTheory.gaussianPDFReal 0 1 s

private lemma hasDerivAt_stdNormalCdf_neg (s : ℝ) :
    HasDerivAt (fun u : ℝ ↦ stdNormalCdf (-u)) (-ProbabilityTheory.gaussianPDFReal 0 1 s) s := by
  rw [stdNormalCdf_def]
  refine ((TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero (-s)).comp s
    (hasDerivAt_id s).neg).congr_deriv ?_
  rw [TauCeti.Probability.gaussianPDFReal_zero_neg]
  ring

private lemma one_sub_two_stdNormalCdf_neg_pos {s : ℝ} (hs : 0 < s) :
    0 < 1 - 2 * stdNormalCdf (-s) := by
  have hlt := TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero (neg_lt_zero.mpr hs)
  rw [TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero] at hlt
  rw [stdNormalCdf_apply]
  linarith

private lemma hasDerivAt_nonrevScaledEff {s : ℝ} (hs : 0 < s) :
    HasDerivAt nonrevScaledEff
      (s * nonrevNumer s / (1 - 2 * stdNormalCdf (-s)) ^ 2) s := by
  have hden_ne : 1 - 2 * stdNormalCdf (-s) ≠ 0 := (one_sub_two_stdNormalCdf_neg_pos hs).ne'
  have hnum : HasDerivAt (fun u : ℝ ↦ u ^ 2 * stdNormalCdf (-u))
      (2 * s * stdNormalCdf (-s) + s ^ 2 * (-ProbabilityTheory.gaussianPDFReal 0 1 s)) s :=
    ((hasDerivAt_pow 2 s).fun_mul (hasDerivAt_stdNormalCdf_neg s)).congr_deriv (by simp)
  have hden : HasDerivAt (fun u : ℝ ↦ 1 - 2 * stdNormalCdf (-u))
      (-(2 * (-ProbabilityTheory.gaussianPDFReal 0 1 s))) s :=
    ((hasDerivAt_stdNormalCdf_neg s).const_mul 2).const_sub 1
  refine (hnum.div hden hden_ne).congr_deriv ?_
  rw [nonrevNumer]
  ring

private lemma nonrevNumer_zero : nonrevNumer 0 = 0 := by
  rw [nonrevNumer, neg_zero, stdNormalCdf_apply,
    TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]
  ring

private lemma tendsto_nonrevNumer_atTop :
    Filter.Tendsto nonrevNumer Filter.atTop (𝓝 0) := by
  have hcdf : Filter.Tendsto (fun s : ℝ ↦ stdNormalCdf (-s)) Filter.atTop (𝓝 0) := by
    refine ProbabilityTheory.tendsto_gaussianQ_atTop.congr fun s ↦ ?_
    rw [ProbabilityTheory.gaussianQ_eq_cdf_neg, stdNormalCdf_apply]
  have hexp : Filter.Tendsto (fun s : ℝ ↦ s * Real.exp (-(s ^ 2 / 2))) Filter.atTop (𝓝 0) := by
    refine squeeze_zero' (eventually_gt_atTop (0 : ℝ) |>.mono fun s hs ↦ by positivity)
      (eventually_gt_atTop (0 : ℝ) |>.mono fun s hs ↦ ?_)
      ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop tendsto_id)
    have hle_exp : s ^ 2 / 2 ≤ Real.exp (s ^ 2 / 2) := by
      linarith [Real.add_one_le_exp (s ^ 2 / 2)]
    have hinv : Real.exp (-(s ^ 2 / 2)) ≤ (s ^ 2 / 2)⁻¹ := by
      rw [Real.exp_neg]
      exact inv_anti₀ (by positivity) hle_exp
    calc
      s * Real.exp (-(s ^ 2 / 2)) ≤ s * (s ^ 2 / 2)⁻¹ :=
        mul_le_mul_of_nonneg_left hinv hs.le
      _ = 2 / s := by field_simp [hs.ne']
  have hmul : Filter.Tendsto (fun s : ℝ ↦ s * ProbabilityTheory.gaussianPDFReal 0 1 s)
      Filter.atTop (𝓝 0) := by
    have hmul_eq :
        (fun s : ℝ ↦ s * ProbabilityTheory.gaussianPDFReal 0 1 s) =
          fun s : ℝ ↦ (Real.sqrt (2 * Real.pi))⁻¹ * (s * Real.exp (-(s ^ 2 / 2))) := by
      ext s
      rw [TauCeti.Probability.gaussianPDFReal_zero_one]
      ring
    rw [hmul_eq]
    simpa only [mul_zero] using hexp.const_mul (Real.sqrt (2 * Real.pi))⁻¹
  have hlim : Filter.Tendsto nonrevNumer Filter.atTop (𝓝 (2 * 0 * (1 - 2 * 0) - 0)) :=
    ((hcdf.const_mul 2).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub (hcdf.const_mul 2))).sub hmul
  simpa only [mul_zero, sub_zero, mul_one] using hlim

private lemma hasDerivAt_nonrevNumer (s : ℝ) :
    HasDerivAt nonrevNumer (ProbabilityTheory.gaussianPDFReal 0 1 s * nonrevKernel s) s := by
  have h1 : HasDerivAt (fun u : ℝ ↦ 2 * stdNormalCdf (-u) * (1 - 2 * stdNormalCdf (-u)))
      (2 * (-ProbabilityTheory.gaussianPDFReal 0 1 s) * (1 - 2 * stdNormalCdf (-s)) +
        2 * stdNormalCdf (-s) * (-(2 * (-ProbabilityTheory.gaussianPDFReal 0 1 s)))) s :=
    ((hasDerivAt_stdNormalCdf_neg s).const_mul 2).fun_mul
      (((hasDerivAt_stdNormalCdf_neg s).const_mul 2).const_sub 1)
  have h2 : HasDerivAt (fun u : ℝ ↦ u * ProbabilityTheory.gaussianPDFReal 0 1 u)
      (1 * ProbabilityTheory.gaussianPDFReal 0 1 s +
        s * (-(s - 0) / ((1 : ℝ≥0) : ℝ) * ProbabilityTheory.gaussianPDFReal 0 1 s)) s :=
    (hasDerivAt_id s).fun_mul (TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 s)
  refine (h1.sub h2).congr_deriv ?_
  simp only [sub_zero, NNReal.coe_one, div_one]
  rw [nonrevKernel]
  ring

private lemma hasDerivAt_nonrevKernel (s : ℝ) :
    HasDerivAt nonrevKernel (nonrevKernelDeriv s) s := by
  refine (((hasDerivAt_pow 2 s).add ((hasDerivAt_stdNormalCdf_neg s).const_mul 8)).sub_const
    3).congr_deriv ?_
  rw [nonrevKernelDeriv]
  ring

private lemma strictMonoOn_nonrevKernelDeriv :
    StrictMonoOn nonrevKernelDeriv (Set.Ici 0) := by
  intro x hx y hy hxy
  rw [nonrevKernelDeriv, nonrevKernelDeriv]
  have hanti := TauCeti.Probability.antitoneOn_gaussianPDFReal 0 1 hx hy hxy.le
  linarith

private lemma nonrevKernelDeriv_zero_lt : nonrevKernelDeriv 0 < 0 := by
  rw [nonrevKernelDeriv, TauCeti.Probability.gaussianPDFReal_zero_one]
  simp only [mul_zero, zero_pow (by norm_num : 2 ≠ 0), zero_div, neg_zero, Real.exp_zero,
    mul_one]
  have hpos : 0 < (Real.sqrt (2 * Real.pi))⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
  linarith

private lemma nonrevKernelDeriv_one_pos : 0 < nonrevKernelDeriv 1 := by
  rw [nonrevKernelDeriv]
  have hpdf := gaussianPDFReal_zero_one_le 1 1
  rw [Real.expNegTaylorPoly_succ, Real.expNegTaylorPoly_succ, Real.expNegTaylorPoly_succ,
    Real.expNegTaylorPoly_zero] at hpdf
  norm_num at hpdf
  linarith

private lemma nonrevKernel_zero : nonrevKernel 0 = 1 := by
  rw [nonrevKernel, neg_zero, stdNormalCdf_apply,
    TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]
  ring

private lemma nonrevKernel_one_neg : nonrevKernel 1 < 0 := by
  rw [nonrevKernel, stdNormalCdf_apply]
  have hcdf := stdNormalCdf_neg_le 1 zero_le_one (by
    rw [Real.gaussianTailTaylorPoly_succ, Real.gaussianTailTaylorPoly_succ,
      Real.gaussianTailTaylorPoly_zero]
    norm_num)
  rw [Real.gaussianTailTaylorPoly_succ, Real.gaussianTailTaylorPoly_succ,
    Real.gaussianTailTaylorPoly_zero, stdNormalCdf_apply] at hcdf
  norm_num at hcdf
  linarith

private lemma nonrevKernel_two_pos : 0 < nonrevKernel 2 := by
  rw [nonrevKernel, stdNormalCdf_apply]
  have hpos := TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero (-2)
  linarith

private lemma exists_nonrevKernel_roots :
    ∃ s₁ ∈ Set.Ioo (0 : ℝ) 1, ∃ s₂ ∈ Set.Ioo (1 : ℝ) 2,
      (∀ s ∈ Set.Ioo 0 s₁, 0 < nonrevKernel s) ∧
      (∀ s ∈ Set.Ioo s₁ s₂, nonrevKernel s < 0) ∧
      (∀ s ∈ Set.Ioi s₂, 0 < nonrevKernel s) := by
  have hk_cont : Continuous nonrevKernel :=
    Differentiable.continuous fun s ↦ (hasDerivAt_nonrevKernel s).differentiableAt
  have hkd_cont : Continuous nonrevKernelDeriv := by
    have hkd_eq :
        nonrevKernelDeriv = fun s ↦ 2 * s - 8 * ProbabilityTheory.gaussianPDFReal 0 1 s := rfl
    rw [hkd_eq]
    have hpdf_cont : Continuous (ProbabilityTheory.gaussianPDFReal 0 1) :=
      Differentiable.continuous fun s ↦
        (TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 s).differentiableAt
    fun_prop
  obtain ⟨s₀, hs₀_mem, hs₀_zero⟩ := intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1)
    hkd_cont.continuousOn ⟨nonrevKernelDeriv_zero_lt.le, nonrevKernelDeriv_one_pos.le⟩
  have hs₀_pos : 0 < s₀ := hs₀_mem.1.lt_of_ne' fun h0 ↦ by
    rw [h0] at hs₀_zero
    linarith [nonrevKernelDeriv_zero_lt, hs₀_zero]
  have hs₀_lt : s₀ < 1 := hs₀_mem.2.lt_of_ne fun h1 ↦
    by linarith [nonrevKernelDeriv_one_pos, show nonrevKernelDeriv 1 = 0 by rw [← h1, hs₀_zero]]
  have hk_anti_left : StrictAntiOn nonrevKernel (Set.Icc 0 s₀) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 s₀) hk_cont.continuousOn fun s hs ↦ ?_
    rw [interior_Icc] at hs; rw [(hasDerivAt_nonrevKernel s).deriv, ← hs₀_zero]
    exact strictMonoOn_nonrevKernelDeriv hs.1.le hs₀_mem.1 hs.2
  have hk_mono_mid : StrictMonoOn nonrevKernel (Set.Icc s₀ 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc s₀ 1) hk_cont.continuousOn fun s hs ↦ ?_
    rw [interior_Icc] at hs; rw [(hasDerivAt_nonrevKernel s).deriv, ← hs₀_zero]
    exact strictMonoOn_nonrevKernelDeriv hs₀_mem.1 (hs₀_mem.1.trans hs.1.le) hs.1
  have hk_mono_right : StrictMonoOn nonrevKernel (Set.Ici 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 1) hk_cont.continuousOn fun s hs ↦ ?_
    rw [interior_Ici] at hs; rw [(hasDerivAt_nonrevKernel s).deriv]
    exact nonrevKernelDeriv_one_pos.trans
      (strictMonoOn_nonrevKernelDeriv zero_le_one (zero_le_one.trans hs.le) hs)
  have hks₀_neg : nonrevKernel s₀ < 0 :=
    (hk_mono_mid ⟨le_rfl, hs₀_lt.le⟩ ⟨hs₀_lt.le, le_rfl⟩ hs₀_lt).trans nonrevKernel_one_neg
  obtain ⟨s₁, hs₁_mem, hs₁_zero⟩ := intermediate_value_Icc' hs₀_pos.le hk_cont.continuousOn
    ⟨hks₀_neg.le, by rw [nonrevKernel_zero]; exact zero_le_one⟩
  have hs₁_pos : 0 < s₁ := hs₁_mem.1.lt_of_ne' fun h0 ↦ by
    rw [h0] at hs₁_zero
    linarith [nonrevKernel_zero, hs₁_zero]
  have hs₁_lt_s₀ : s₁ < s₀ := hs₁_mem.2.lt_of_ne fun h1 ↦
    by linarith [hks₀_neg, show nonrevKernel s₀ = 0 by rw [← h1, hs₁_zero]]
  obtain ⟨s₂, hs₂_mem, hs₂_zero⟩ := intermediate_value_Icc (by norm_num : (1 : ℝ) ≤ 2)
    hk_cont.continuousOn ⟨nonrevKernel_one_neg.le, nonrevKernel_two_pos.le⟩
  have hs₂_gt : 1 < s₂ := hs₂_mem.1.lt_of_ne' fun h1 ↦
    by linarith [nonrevKernel_one_neg, show nonrevKernel 1 = 0 by rw [← h1, hs₂_zero]]
  have hs₂_lt : s₂ < 2 := hs₂_mem.2.lt_of_ne fun h2 ↦
    by linarith [nonrevKernel_two_pos, show nonrevKernel 2 = 0 by rw [← h2, hs₂_zero]]
  refine ⟨s₁, ⟨hs₁_pos, hs₁_lt_s₀.trans hs₀_lt⟩, s₂, ⟨hs₂_gt, hs₂_lt⟩, ?_, ?_, ?_⟩
  · intro s hs; rw [← hs₁_zero]
    exact hk_anti_left ⟨hs.1.le, hs.2.le.trans hs₁_mem.2⟩ hs₁_mem hs.2
  · intro s hs
    rcases le_total s s₀ with hle | hge
    · rw [← hs₁_zero]; exact hk_anti_left hs₁_mem ⟨hs₁_mem.1.trans hs.1.le, hle⟩ hs.1
    · rcases le_total s 1 with hle1 | hge1
      · rcases eq_or_lt_of_le hle1 with rfl | hlt1
        · exact nonrevKernel_one_neg
        · exact (hk_mono_mid ⟨hge, hle1⟩ ⟨hs₀_lt.le, le_rfl⟩ hlt1).trans nonrevKernel_one_neg
      · rw [← hs₂_zero]; exact hk_mono_right hge1 hs₂_mem.1 hs.2
  · intro s hs; rw [← hs₂_zero]
    exact hk_mono_right hs₂_mem.1 (hs₂_mem.1.trans hs.le) hs

private lemma exists_nonrevNumer_root :
    ∃ s_star ∈ Set.Ioi (0 : ℝ),
      nonrevNumer s_star = 0 ∧
      (∀ s ∈ Set.Ioo 0 s_star, 0 < nonrevNumer s) ∧
      (∀ s ∈ Set.Ioi s_star, nonrevNumer s < 0) := by
  obtain ⟨s₁, hs₁, s₂, hs₂, hk_pos1, hk_neg, hk_pos2⟩ := exists_nonrevKernel_roots
  have hn_cont : Continuous nonrevNumer :=
    Differentiable.continuous fun s ↦ (hasDerivAt_nonrevNumer s).differentiableAt
  have hn_mono1 : StrictMonoOn nonrevNumer (Set.Icc 0 s₁) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 s₁) hn_cont.continuousOn fun s hs ↦ ?_
    rw [interior_Icc] at hs; rw [(hasDerivAt_nonrevNumer s).deriv]
    exact mul_pos (ProbabilityTheory.gaussianPDFReal_pos 0 1 s one_ne_zero) (hk_pos1 s hs)
  have hn_anti : StrictAntiOn nonrevNumer (Set.Icc s₁ s₂) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc s₁ s₂) hn_cont.continuousOn fun s hs ↦ ?_
    rw [interior_Icc] at hs; rw [(hasDerivAt_nonrevNumer s).deriv]
    exact mul_neg_of_pos_of_neg (ProbabilityTheory.gaussianPDFReal_pos 0 1 s one_ne_zero)
      (hk_neg s hs)
  have hn_mono2 : StrictMonoOn nonrevNumer (Set.Ici s₂) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici s₂) hn_cont.continuousOn fun s hs ↦ ?_
    rw [interior_Ici] at hs; rw [(hasDerivAt_nonrevNumer s).deriv]
    exact mul_pos (ProbabilityTheory.gaussianPDFReal_pos 0 1 s one_ne_zero) (hk_pos2 s hs)
  have hn_neg_right : ∀ s ∈ Set.Ici s₂, nonrevNumer s < 0 := by
    intro s hs
    have hlt : nonrevNumer s < nonrevNumer (s + 1) :=
      hn_mono2 hs (hs.trans (lt_add_one s).le) (lt_add_one s)
    have hle : nonrevNumer (s + 1) ≤ 0 := by
      refine ge_of_tendsto tendsto_nonrevNumer_atTop (eventually_atTop.mpr ⟨s + 1, fun u hu ↦ ?_⟩)
      rcases eq_or_lt_of_le hu with rfl | hlt'
      · exact le_rfl
      · exact (hn_mono2 (hs.trans (lt_add_one s).le)
          (hs.trans ((lt_add_one s).le.trans hu)) hlt').le
    exact hlt.trans_le hle
  have hns₁_pos : 0 < nonrevNumer s₁ := by
    rw [← nonrevNumer_zero]; exact hn_mono1 ⟨le_rfl, hs₁.1.le⟩ ⟨hs₁.1.le, le_rfl⟩ hs₁.1
  have hns₂_neg : nonrevNumer s₂ < 0 := hn_neg_right s₂ le_rfl
  obtain ⟨s_star, hs_mem, hs_zero⟩ := intermediate_value_Icc' (by linarith [hs₁.2, hs₂.1])
    hn_cont.continuousOn ⟨hns₂_neg.le, hns₁_pos.le⟩
  have hs_gt_s₁ : s₁ < s_star := hs_mem.1.lt_of_ne' fun h1 ↦
    by linarith [hns₁_pos, show nonrevNumer s₁ = 0 by rw [← h1, hs_zero]]
  have hs_lt_s₂ : s_star < s₂ := hs_mem.2.lt_of_ne fun h2 ↦
    by linarith [hns₂_neg, show nonrevNumer s₂ = 0 by rw [← h2, hs_zero]]
  refine ⟨s_star, hs₁.1.trans hs_gt_s₁, hs_zero, ?_, ?_⟩
  · intro s hs
    rcases le_total s s₁ with hle | hge
    · rw [← nonrevNumer_zero]; exact hn_mono1 ⟨le_rfl, hs₁.1.le⟩ ⟨hs.1.le, hle⟩ hs.1
    · rw [← hs_zero]; exact hn_anti ⟨hge, hs.2.le.trans hs_mem.2⟩ hs_mem hs.2
  · intro s hs
    rcases le_total s s₂ with hle | hge
    · rw [← hs_zero]; exact hn_anti hs_mem ⟨hs_mem.1.trans hs.le, hle⟩ hs
    · exact hn_neg_right s hge

private lemma sign_mono_anti_max_local {f f' : ℝ → ℝ} {x₀ : ℝ} (hx₀ : 0 < x₀)
    (hderiv : ∀ x > 0, HasDerivAt f (f' x) x)
    (hpos : ∀ t ∈ Set.Ioo 0 x₀, 0 < f' t) (hneg : ∀ t ∈ Set.Ioi x₀, f' t < 0)
    {x : ℝ} (hx : 0 < x) (hne : x ≠ x₀) : f x < f x₀ := by
  have hcont : ContinuousOn f (Set.Ioi 0) :=
    fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (strictMonoOn_of_deriv_pos (convex_Ioc 0 x₀) (hcont.mono Set.Ioc_subset_Ioi_self)
      fun t ht ↦ by rw [interior_Ioc] at ht; rw [(hderiv t ht.1).deriv]; exact hpos t ht)
      ⟨hx, hlt.le⟩ ⟨hx₀, le_rfl⟩ hlt
  · exact (strictAntiOn_of_deriv_neg (convex_Ici x₀) (hcont.mono fun t ht ↦ hx₀.trans_le ht)
      fun t ht ↦ by rw [interior_Ici] at ht; rw [(hderiv t (hx₀.trans ht)).deriv]; exact hneg t ht)
      le_rfl hgt.le hgt

private lemma existsUnique_nonrevScaledOpt :
    ∃! s ∈ Set.Ioi (0 : ℝ), IsMaxOn nonrevScaledEff (Set.Ioi 0) s := by
  obtain ⟨s_star, hs_pos, _hs_zero, hn_pos, hn_neg⟩ := exists_nonrevNumer_root
  have hs_pos' : 0 < s_star := Set.mem_Ioi.mp hs_pos
  have hstrict : ∀ s > 0, s ≠ s_star → nonrevScaledEff s < nonrevScaledEff s_star := by
    intro s hs hne
    refine sign_mono_anti_max_local hs_pos' (fun t ht ↦ hasDerivAt_nonrevScaledEff ht)
      (fun t ht ↦ ?_) (fun t ht ↦ ?_) hs hne
    · have hden := one_sub_two_stdNormalCdf_neg_pos ht.1
      exact div_pos (mul_pos ht.1 (hn_pos t ht)) (sq_pos_of_pos hden)
    · have ht_pos : 0 < t := hs_pos'.trans ht
      have hden := one_sub_two_stdNormalCdf_neg_pos ht_pos
      exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg ht_pos (hn_neg t ht)) (sq_pos_of_pos hden)
  refine ⟨s_star, ⟨hs_pos, fun s hs ↦ ?_⟩, fun s ⟨hs, hmax⟩ ↦ ?_⟩
  · rcases eq_or_ne s s_star with rfl | hne
    · exact le_rfl
    · exact (hstrict s hs hne).le
  · by_contra hne
    have hlt := hstrict s hs hne
    have hle : nonrevScaledEff s_star ≤ nonrevScaledEff s := hmax hs_pos
    linarith

private lemma temperingNonrevEff_eq_scaled {c : ℝ} (hc : 0 < c) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    temperingNonrevEff c ℓ = (8 / c ^ 2) * nonrevScaledEff (c * ℓ / 2) := by
  rw [temperingNonrevEff_eq hc hℓ, nonrevScaledEff]
  have hc_ne : c ≠ 0 := hc.ne'
  have hℓ_ne : ℓ ≠ 0 := hℓ.ne'
  field_simp [hc_ne, hℓ_ne]
  ring

/-- For every $c > 0$, there is a unique $\ell_{**} \in (0, \infty)$ maximizing the non-reversible
tempering efficiency function $\mathrm{eff}(\ell)$. -/
theorem existsUnique_temperingNonrevOpt {c : ℝ} (hc : 0 < c) :
    ∃! ℓ_star2 ∈ Set.Ioi (0 : ℝ), IsMaxOn (temperingNonrevEff c) (Set.Ioi 0) ℓ_star2 := by
  obtain ⟨s_star, ⟨hs_pos, hs_max⟩, hs_uniq⟩ := existsUnique_nonrevScaledOpt
  have hs_pos' : 0 < s_star := Set.mem_Ioi.mp hs_pos
  refine ⟨2 * s_star / c, ⟨Set.mem_Ioi.mpr (div_pos (mul_pos two_pos hs_pos') hc),
      fun ℓ hℓ ↦ ?_⟩, fun ℓ ⟨hℓ, hmax⟩ ↦ ?_⟩
  · have hℓ_pos : 0 < ℓ := Set.mem_Ioi.mp hℓ
    have hopt_pos : 0 < 2 * s_star / c := div_pos (mul_pos two_pos hs_pos') hc
    change temperingNonrevEff c ℓ ≤ temperingNonrevEff c (2 * s_star / c)
    rw [temperingNonrevEff_eq_scaled hc hℓ_pos, temperingNonrevEff_eq_scaled hc hopt_pos,
      show c * (2 * s_star / c) / 2 = s_star by field_simp [hc.ne']]
    exact mul_le_mul_of_nonneg_left
      (hs_max (Set.mem_Ioi.mpr (half_pos (mul_pos hc hℓ_pos)))) (by positivity)
  · have hℓ_pos : 0 < ℓ := Set.mem_Ioi.mp hℓ
    have hs_eq : c * ℓ / 2 = s_star := by
      refine hs_uniq (c * ℓ / 2) ⟨Set.mem_Ioi.mpr (half_pos (mul_pos hc hℓ_pos)),
        fun s hs ↦ ?_⟩
      have hs_pos'' : 0 < s := Set.mem_Ioi.mp hs
      have h2sc : 0 < 2 * s / c := div_pos (mul_pos two_pos hs_pos'') hc
      have hle : temperingNonrevEff c (2 * s / c) ≤ temperingNonrevEff c ℓ :=
        hmax (Set.mem_Ioi.mpr h2sc)
      rw [temperingNonrevEff_eq_scaled hc hℓ_pos, temperingNonrevEff_eq_scaled hc h2sc,
        show c * (2 * s / c) / 2 = s by field_simp [hc.ne']] at hle
      exact (mul_le_mul_iff_right₀ (div_pos (by norm_num) (sq_pos_of_pos hc))).mp hle
    field_simp [hc.ne']
    linarith

/-- Optimal scaling parameter $\ell_{**} = \ell_{**}(c)$ maximizing the non-reversible tempering
efficiency function. -/
def temperingNonrevOpt (c : ℝ) : ℝ :=
  Classical.choose (existsUnique_temperingNonrevOpt zero_lt_one).exists / c

private lemma temperingNonrevOpt_eq (c : ℝ) :
    temperingNonrevOpt c = 2 * Classical.choose existsUnique_nonrevScaledOpt.exists / c := by
  obtain ⟨s_star, ⟨hs_pos, hs_max⟩, hs_uniq⟩ := existsUnique_nonrevScaledOpt
  have hs_pos' : 0 < s_star := Set.mem_Ioi.mp hs_pos
  have h1 : Classical.choose (existsUnique_temperingNonrevOpt zero_lt_one).exists =
      2 * s_star := by
    refine (existsUnique_temperingNonrevOpt zero_lt_one).unique
      (Classical.choose_spec (existsUnique_temperingNonrevOpt zero_lt_one).exists)
      ⟨Set.mem_Ioi.mpr (mul_pos two_pos hs_pos'), fun ℓ hℓ ↦ ?_⟩
    have hℓ_pos : 0 < ℓ := Set.mem_Ioi.mp hℓ
    have h2s_pos : 0 < 2 * s_star := mul_pos two_pos hs_pos'
    change temperingNonrevEff 1 ℓ ≤ temperingNonrevEff 1 (2 * s_star)
    rw [temperingNonrevEff_eq_scaled zero_lt_one hℓ_pos,
      temperingNonrevEff_eq_scaled zero_lt_one h2s_pos,
      show (1 : ℝ) * (2 * s_star) / 2 = s_star by ring]
    exact mul_le_mul_of_nonneg_left
      (hs_max (Set.mem_Ioi.mpr (half_pos (mul_pos zero_lt_one hℓ_pos)))) (by positivity)
  have h2 : Classical.choose existsUnique_nonrevScaledOpt.exists = s_star :=
    hs_uniq _ (Classical.choose_spec existsUnique_nonrevScaledOpt.exists)
  rw [temperingNonrevOpt, h1, h2]

private lemma nonrevScaledOpt_pos :
    0 < Classical.choose existsUnique_nonrevScaledOpt.exists :=
  Set.mem_Ioi.mp (Classical.choose_spec existsUnique_nonrevScaledOpt.exists).1

private lemma nonrevScaledOpt_isMaxOn :
    IsMaxOn nonrevScaledEff (Set.Ioi 0) (Classical.choose existsUnique_nonrevScaledOpt.exists) :=
  (Classical.choose_spec existsUnique_nonrevScaledOpt.exists).2

/-- For $c > 0$, the optimal non-reversible scaling $\ell_{**}(c)$ is strictly positive. -/
theorem temperingNonrevOpt_pos {c : ℝ} (hc : 0 < c) : 0 < temperingNonrevOpt c := by
  rw [temperingNonrevOpt_eq]
  exact div_pos (mul_pos two_pos nonrevScaledOpt_pos) hc

/-- For $c > 0$, $\ell_{**}(c)$ maximizes `temperingNonrevEff c` on $(0, \infty)$. -/
theorem isMaxOn_temperingNonrevEff {c : ℝ} (hc : 0 < c) :
    IsMaxOn (temperingNonrevEff c) (Set.Ioi 0) (temperingNonrevOpt c) := by
  intro ℓ hℓ
  have hℓ_pos : 0 < ℓ := Set.mem_Ioi.mp hℓ
  change temperingNonrevEff c ℓ ≤ temperingNonrevEff c (temperingNonrevOpt c)
  rw [temperingNonrevEff_eq_scaled hc hℓ_pos,
    temperingNonrevEff_eq_scaled hc (temperingNonrevOpt_pos hc)]
  have hmul : c * temperingNonrevOpt c / 2 =
      Classical.choose existsUnique_nonrevScaledOpt.exists := by
    rw [temperingNonrevOpt_eq]
    field_simp [hc.ne']
  rw [hmul]
  exact mul_le_mul_of_nonneg_left
    (nonrevScaledOpt_isMaxOn (Set.mem_Ioi.mpr (half_pos (mul_pos hc hℓ_pos)))) (by positivity)

private lemma nonrevScaledEff_strictMax_of_root {s_root : ℝ} (hr_pos : 0 < s_root)
    (hn_pos : ∀ s ∈ Set.Ioo 0 s_root, 0 < nonrevNumer s)
    (hn_neg : ∀ s ∈ Set.Ioi s_root, nonrevNumer s < 0) :
    ∀ s > 0, s ≠ s_root → nonrevScaledEff s < nonrevScaledEff s_root := by
  intro s hs hs_ne
  refine sign_mono_anti_max_local hr_pos (fun t ht ↦ hasDerivAt_nonrevScaledEff ht)
    (fun t ht ↦ ?_) (fun t ht ↦ ?_) hs hs_ne
  · have hden := one_sub_two_stdNormalCdf_neg_pos ht.1
    exact div_pos (mul_pos ht.1 (hn_pos t ht)) (sq_pos_of_pos hden)
  · have ht_pos : 0 < t := hr_pos.trans ht
    have hden := one_sub_two_stdNormalCdf_neg_pos ht_pos
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg ht_pos (hn_neg t ht)) (sq_pos_of_pos hden)

/-- For $c > 0$, $\ell_{**}(c)$ is the strict global maximizer of `temperingNonrevEff c` on
$(0, \infty)$. -/
theorem isStrictMaxOn_temperingNonrevEff {c : ℝ} (hc : 0 < c) :
    ∀ ℓ > 0, ℓ ≠ temperingNonrevOpt c →
      temperingNonrevEff c ℓ < temperingNonrevEff c (temperingNonrevOpt c) := by
  intro ℓ hℓ hne
  obtain ⟨s_root, hr_pos, _hr_zero, hn_pos, hn_neg⟩ := exists_nonrevNumer_root
  have hr_pos' : 0 < s_root := Set.mem_Ioi.mp hr_pos
  have hstrict_root := nonrevScaledEff_strictMax_of_root hr_pos' hn_pos hn_neg
  have hroot_eq : s_root = Classical.choose existsUnique_nonrevScaledOpt.exists := by
    refine existsUnique_nonrevScaledOpt.unique ⟨hr_pos, fun s hs ↦ ?_⟩
      (Classical.choose_spec existsUnique_nonrevScaledOpt.exists)
    rcases eq_or_ne s s_root with rfl | hs_ne
    · exact le_rfl
    · exact (hstrict_root s hs hs_ne).le
  have hs_ne : c * ℓ / 2 ≠ s_root := by
    intro heq
    apply hne
    rw [temperingNonrevOpt_eq, ← hroot_eq]
    field_simp [hc.ne']
    linarith
  rw [temperingNonrevEff_eq_scaled hc hℓ,
    temperingNonrevEff_eq_scaled hc (temperingNonrevOpt_pos hc)]
  have hmul : c * temperingNonrevOpt c / 2 = s_root := by
    rw [temperingNonrevOpt_eq, ← hroot_eq]
    field_simp [hc.ne']
  rw [hmul]
  exact mul_lt_mul_of_pos_left
    (hstrict_root (c * ℓ / 2) (half_pos (mul_pos hc hℓ)) hs_ne) (by positivity)

private lemma nonrevScaledOpt_mem_Ioo :
    Classical.choose existsUnique_nonrevScaledOpt.exists ∈
      Set.Ioo (8642 / 10000 : ℝ) (8643 / 10000) := by
  obtain ⟨s_root, hr_pos, hr_zero, hn_pos, hn_neg⟩ := exists_nonrevNumer_root
  have hr_pos' : 0 < s_root := Set.mem_Ioi.mp hr_pos
  have hstrict_root := nonrevScaledEff_strictMax_of_root hr_pos' hn_pos hn_neg
  have hroot_eq : Classical.choose existsUnique_nonrevScaledOpt.exists = s_root :=
    (existsUnique_nonrevScaledOpt.unique ⟨hr_pos, fun s hs ↦ by
      rcases eq_or_ne s s_root with rfl | hs_ne
      · exact le_rfl
      · exact (hstrict_root s hs hs_ne).le⟩
      (Classical.choose_spec existsUnique_nonrevScaledOpt.exists)).symm
  rw [hroot_eq]
  have hn_lo : 0 < nonrevNumer (8642 / 10000) := by
    rw [nonrevNumer, stdNormalCdf_apply]
    have hpdf := gaussianPDFReal_zero_one_le 5 (8642 / 10000)
    have hcdf_lo := le_stdNormalCdf_neg 5 (by norm_num : (0 : ℝ) ≤ 8642 / 10000)
    have hcdf_hi := stdNormalCdf_neg_le 5 (by norm_num : (0 : ℝ) ≤ 8642 / 10000) (by
      rw [gaussianTailTaylorPoly_ten]; norm_num)
    rw [expNegTaylorPoly_eleven] at hpdf
    rw [gaussianTailTaylorPoly_eleven, stdNormalCdf_apply] at hcdf_lo
    rw [gaussianTailTaylorPoly_ten, stdNormalCdf_apply] at hcdf_hi
    norm_num at hpdf hcdf_lo hcdf_hi ⊢
    nlinarith
  have hn_hi : nonrevNumer (8643 / 10000) < 0 := by
    rw [nonrevNumer, stdNormalCdf_apply]
    have hpdf := le_gaussianPDFReal_zero_one 5 (8643 / 10000) (by
      rw [expNegTaylorPoly_ten]; norm_num)
    have hcdf_lo := le_stdNormalCdf_neg 5 (by norm_num : (0 : ℝ) ≤ 8643 / 10000)
    have hcdf_hi := stdNormalCdf_neg_le 5 (by norm_num : (0 : ℝ) ≤ 8643 / 10000) (by
      rw [gaussianTailTaylorPoly_ten]; norm_num)
    rw [expNegTaylorPoly_ten] at hpdf
    rw [gaussianTailTaylorPoly_eleven, stdNormalCdf_apply] at hcdf_lo
    rw [gaussianTailTaylorPoly_ten, stdNormalCdf_apply] at hcdf_hi
    norm_num at hpdf hcdf_lo hcdf_hi ⊢
    nlinarith
  refine ⟨?_, ?_⟩
  · by_contra hle
    push Not at hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [← heq, hr_zero] at hn_lo
      exact lt_irrefl (0 : ℝ) hn_lo
    · have hneg := hn_neg (8642 / 10000) hlt
      linarith
  · by_contra hle
    push Not at hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [heq, hr_zero] at hn_hi
      exact lt_irrefl (0 : ℝ) hn_hi
    · have hpos := hn_pos (8643 / 10000) ⟨by norm_num, hlt⟩
      linarith

/-- For $c > 0$, $c\,\ell_{**}(c) \in (1.7284, 1.7286)$. -/
theorem mul_temperingNonrevOpt_mem_Ioo {c : ℝ} (hc : 0 < c) :
    c * temperingNonrevOpt c ∈ Set.Ioo (17284 / 10000 : ℝ) (17286 / 10000) := by
  have hmul : c * temperingNonrevOpt c =
      2 * Classical.choose existsUnique_nonrevScaledOpt.exists := by
    rw [temperingNonrevOpt_eq]
    field_simp [hc.ne']
  rw [hmul]
  obtain ⟨hlo, hhi⟩ := nonrevScaledOpt_mem_Ioo
  exact ⟨by linarith, by linarith⟩

/-- For $c > 0$, $|c\,\ell_{**}(c) - 1.73| < 0.005$. -/
theorem abs_mul_temperingNonrevOpt_sub_lt {c : ℝ} (hc : 0 < c) :
    |c * temperingNonrevOpt c - 1.73| < 0.005 := by
  obtain ⟨hlo, hhi⟩ := mul_temperingNonrevOpt_mem_Ioo hc
  rw [abs_sub_lt_iff]
  constructor <;> linarith

private lemma stdNormalCdf_neg_nonrevScaledOpt_mem_Ioo :
    stdNormalCdf (-Classical.choose existsUnique_nonrevScaledOpt.exists) ∈
      Set.Ioo (19371 / 100000 : ℝ) (193745 / 1000000) := by
  obtain ⟨hlo, hhi⟩ := nonrevScaledOpt_mem_Ioo
  have h_upper :
      stdNormalCdf (-Classical.choose existsUnique_nonrevScaledOpt.exists) <
        193745 / 1000000 := by
    have hlt := TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero (neg_lt_neg hlo)
    have hpoly := stdNormalCdf_neg_le 5 (by norm_num : (0 : ℝ) ≤ 8642 / 10000) (by
      rw [gaussianTailTaylorPoly_ten]; norm_num)
    rw [gaussianTailTaylorPoly_ten, stdNormalCdf_apply] at hpoly
    norm_num at hpoly
    rw [stdNormalCdf_apply]
    linarith
  have h_lower :
      (19371 / 100000 : ℝ) <
        stdNormalCdf (-Classical.choose existsUnique_nonrevScaledOpt.exists) := by
    have hlt := TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero (neg_lt_neg hhi)
    have hpoly := le_stdNormalCdf_neg 5 (by norm_num : (0 : ℝ) ≤ 8643 / 10000)
    rw [gaussianTailTaylorPoly_eleven, stdNormalCdf_apply] at hpoly
    norm_num at hpoly
    rw [stdNormalCdf_apply]
    linarith
  exact ⟨h_lower, h_upper⟩

/-- For $c > 0$, $|\mathrm{acc}(\ell_{**}(c)) - 0.387| < 0.0005$. -/
theorem abs_temperingAcc_temperingNonrevOpt_sub_lt {c : ℝ} (hc : 0 < c) :
    |temperingAcc c (temperingNonrevOpt c) - 0.387| < 0.0005 := by
  have harg : -c * temperingNonrevOpt c / 2 =
      -Classical.choose existsUnique_nonrevScaledOpt.exists := by
    rw [temperingNonrevOpt_eq]
    field_simp [hc.ne']
  rw [temperingAcc_apply, harg]
  obtain ⟨hlo, hhi⟩ := stdNormalCdf_neg_nonrevScaledOpt_mem_Ioo
  rw [abs_sub_lt_iff]
  constructor <;> linarith

/-- For $c > 0$, $c^2\,\mathrm{eff}(\ell_{**}(c)) \in (1.889, 1.891)$ in the non-reversible case.
-/
theorem sq_mul_temperingNonrevEff_temperingNonrevOpt_mem_Ioo {c : ℝ} (hc : 0 < c) :
    c ^ 2 * temperingNonrevEff c (temperingNonrevOpt c) ∈
      Set.Ioo (1889 / 1000 : ℝ) (1891 / 1000) := by
  have heq : c ^ 2 * temperingNonrevEff c (temperingNonrevOpt c) =
      8 * (Classical.choose existsUnique_nonrevScaledOpt.exists) ^ 2 *
        stdNormalCdf (-Classical.choose existsUnique_nonrevScaledOpt.exists) /
        (1 - 2 * stdNormalCdf (-Classical.choose existsUnique_nonrevScaledOpt.exists)) := by
    rw [temperingNonrevEff_eq hc (temperingNonrevOpt_pos hc), temperingNonrevOpt_eq]
    field_simp [hc.ne']
    ring
  rw [heq]
  set s := Classical.choose existsUnique_nonrevScaledOpt.exists
  obtain ⟨hs_lo, hs_hi⟩ := nonrevScaledOpt_mem_Ioo
  obtain ⟨hp_lo, hp_hi⟩ := stdNormalCdf_neg_nonrevScaledOpt_mem_Ioo
  have hden_pos : 0 < 1 - 2 * stdNormalCdf (-s) := by linarith
  have hsq_lo : (8642 / 10000 : ℝ) ^ 2 < s ^ 2 := by nlinarith
  have hsq_hi : s ^ 2 < (8643 / 10000 : ℝ) ^ 2 := by nlinarith
  have h_lower :
      (1889 / 1000 : ℝ) < 8 * s ^ 2 * stdNormalCdf (-s) / (1 - 2 * stdNormalCdf (-s)) := by
    rw [lt_div_iff₀ hden_pos]
    have h1 :
        (1889 / 1000 : ℝ) * (1 - 2 * stdNormalCdf (-s)) <
          (1889 / 1000 : ℝ) * (1 - 2 * (19371 / 100000 : ℝ)) := by linarith
    have h2 :
        8 * (8642 / 10000 : ℝ) ^ 2 * (19371 / 100000 : ℝ) < 8 * s ^ 2 * stdNormalCdf (-s) :=
      mul_lt_mul' (mul_lt_mul_of_pos_left hsq_lo (by norm_num)).le hp_lo
        (by norm_num) (by positivity)
    linarith
  have h_upper :
      8 * s ^ 2 * stdNormalCdf (-s) / (1 - 2 * stdNormalCdf (-s)) < (1891 / 1000 : ℝ) := by
    rw [div_lt_iff₀ hden_pos]
    have h1 :
        8 * s ^ 2 * stdNormalCdf (-s) < 8 * (8643 / 10000 : ℝ) ^ 2 * (193745 / 1000000 : ℝ) :=
      mul_lt_mul' (mul_lt_mul_of_pos_left hsq_hi (by norm_num)).le hp_hi
        (TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero _).le (by positivity)
    have h2 :
        (1891 / 1000 : ℝ) * (1 - 2 * (193745 / 1000000 : ℝ)) <
          (1891 / 1000 : ℝ) * (1 - 2 * stdNormalCdf (-s)) := by linarith
    linarith
  exact ⟨h_lower, h_upper⟩

/-- For $c > 0$, $|c^2\,\mathrm{eff}(\ell_{**}(c)) - 1.89| < 0.005$ in the non-reversible case.
-/
theorem abs_sq_mul_temperingNonrevEff_temperingNonrevOpt_sub_lt {c : ℝ} (hc : 0 < c) :
    |c ^ 2 * temperingNonrevEff c (temperingNonrevOpt c) - 1.89| < 0.005 := by
  obtain ⟨hlo, hhi⟩ := sq_mul_temperingNonrevEff_temperingNonrevOpt_mem_Ioo hc
  rw [abs_sub_lt_iff]
  constructor <;> linarith

/-! ### Optimal efficiency speed-up ratio and small-spacing limit -/

/-- For $c > 0$, the ratio of optimal non-reversible to optimal reversible tempering efficiency is
independent of $c$. -/
theorem temperingOptEffRatio_eq_const {c : ℝ} (hc : 0 < c) :
    temperingNonrevEff c (temperingNonrevOpt c) / temperingRevEff c (temperingRevOpt c) =
      temperingNonrevEff 1 (temperingNonrevOpt 1) / temperingRevEff 1 (temperingRevOpt 1) := by
  have hrev_c :
      c ^ 2 * temperingRevEff c (temperingRevOpt c) =
        temperingRevEff 1 (temperingRevOpt 1) := by
    rw [temperingRevEff_eq, temperingRevEff_eq, temperingRevOpt, temperingRevOpt]
    field_simp [hc.ne']
  have hnonrev_c :
      c ^ 2 * temperingNonrevEff c (temperingNonrevOpt c) =
        temperingNonrevEff 1 (temperingNonrevOpt 1) := by
    rw [temperingNonrevEff_eq hc (temperingNonrevOpt_pos hc),
      temperingNonrevEff_eq zero_lt_one (temperingNonrevOpt_pos zero_lt_one),
      temperingNonrevOpt_eq, temperingNonrevOpt_eq]
    field_simp [hc.ne']
  have hc_sq : c ^ 2 ≠ 0 := pow_ne_zero 2 hc.ne'
  rw [← hnonrev_c, ← hrev_c]
  field_simp [hc_sq]

/-- For $c > 0$, the optimal efficiency ratio $R$ satisfies
$1.42 < R < 1.43$ and $|R - 1.42| < 0.01$. -/
theorem temperingOptEffRatio_bounds {c : ℝ} (hc : 0 < c) :
    142 / 100 <
      temperingNonrevEff c (temperingNonrevOpt c) / temperingRevEff c (temperingRevOpt c) ∧
    temperingNonrevEff c (temperingNonrevOpt c) / temperingRevEff c (temperingRevOpt c) <
      143 / 100 ∧
    |temperingNonrevEff c (temperingNonrevOpt c) / temperingRevEff c (temperingRevOpt c) -
      142 / 100| < 1 / 100 := by
  obtain ⟨hrev_lo, hrev_hi⟩ := sq_mul_temperingRevEff_temperingRevOpt_mem_Ioo hc
  obtain ⟨hnonrev_lo, hnonrev_hi⟩ := sq_mul_temperingNonrevEff_temperingNonrevOpt_mem_Ioo hc
  have hrev_pos : 0 < c ^ 2 * temperingRevEff c (temperingRevOpt c) := by linarith
  have hratio_eq :
      temperingNonrevEff c (temperingNonrevOpt c) / temperingRevEff c (temperingRevOpt c) =
        (c ^ 2 * temperingNonrevEff c (temperingNonrevOpt c)) /
          (c ^ 2 * temperingRevEff c (temperingRevOpt c)) := by
    have hc_sq : c ^ 2 ≠ 0 := pow_ne_zero 2 hc.ne'
    field_simp [hc_sq]
  rw [hratio_eq]
  have hlo :
      (142 / 100 : ℝ) <
        (c ^ 2 * temperingNonrevEff c (temperingNonrevOpt c)) /
          (c ^ 2 * temperingRevEff c (temperingRevOpt c)) := by
    rw [lt_div_iff₀ hrev_pos]
    nlinarith
  have hhi :
      (c ^ 2 * temperingNonrevEff c (temperingNonrevOpt c)) /
          (c ^ 2 * temperingRevEff c (temperingRevOpt c)) <
        (143 / 100 : ℝ) := by
    rw [div_lt_iff₀ hrev_pos]
    nlinarith
  refine ⟨hlo, hhi, ?_⟩
  rw [abs_sub_lt_iff]
  constructor <;> linarith

/-- For $c > 0$, the asymptotic tempering acceptance rate $\mathrm{acc}(\ell)$ is strictly
decreasing on $[0, \infty)$. -/
theorem strictAntiOn_temperingAcc {c : ℝ} (hc : 0 < c) :
    StrictAntiOn (temperingAcc c) (Set.Ici 0) := by
  intro ℓ₁ _ ℓ₂ _ hlt
  rw [temperingAcc_apply, temperingAcc_apply, stdNormalCdf_apply, stdNormalCdf_apply]
  have harg : -c * ℓ₂ / 2 < -c * ℓ₁ / 2 := by nlinarith
  exact mul_lt_mul_of_pos_left
    (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero harg) two_pos

/-- For $c > 0$, as $\ell \searrow 0$, the asymptotic tempering acceptance rate
$\mathrm{acc}(\ell)$ converges to $1$. -/
theorem tendsto_temperingAcc_nhdsGT_zero {c : ℝ} (hc : 0 < c) :
    Filter.Tendsto (temperingAcc c) (𝓝[>] 0) (𝓝 1) := by
  have hlin_tendsto : Filter.Tendsto (fun ℓ : ℝ ↦ -c * ℓ / 2) (𝓝[>] 0) (𝓝 0) := by
    have hcont : Continuous (fun ℓ : ℝ ↦ -c * ℓ / 2) := by fun_prop
    have h0 : Filter.Tendsto (fun ℓ : ℝ ↦ -c * ℓ / 2) (𝓝 0) (𝓝 (-c * 0 / 2)) :=
      hcont.tendsto 0
    rw [mul_zero, zero_div] at h0
    exact tendsto_nhdsWithin_of_tendsto_nhds h0
  have hlin_neg : ∀ᶠ ℓ in 𝓝[>] (0 : ℝ), -c * ℓ / 2 < 0 :=
    eventually_nhdsWithin_of_forall fun ℓ hℓ ↦ by nlinarith [Set.mem_Ioi.mp hℓ]
  have hcdf_cont :
      Continuous (ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1)) :=
    (TauCeti.Probability.contDiff_cdf_gaussianReal (n := 1) 0 one_ne_zero).continuous
  have hcdf0 :
      Filter.Tendsto (ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1))
        (𝓝[<] 0) (𝓝 (1 / 2)) := by
    have h0 :
        Filter.Tendsto (ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1))
          (𝓝 0) (𝓝 (ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) 0)) :=
      hcdf_cont.tendsto 0
    rw [TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero] at h0
    exact tendsto_nhdsWithin_of_tendsto_nhds h0
  have hcomp :
      Filter.Tendsto
        (fun ℓ : ℝ ↦ 2 * ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) (-c * ℓ / 2))
        (𝓝[>] 0) (𝓝 (2 * (1 / 2))) :=
    (hcdf0.comp (tendsto_nhdsWithin_iff.mpr ⟨hlin_tendsto, hlin_neg⟩)).const_mul 2
  rw [mul_one_div_cancel two_ne_zero] at hcomp
  exact hcomp

/-- For $c > 0$ and $\ell > 0$, the ratio of non-reversible to reversible tempering efficiency
equals $1 / (1 - \mathrm{acc}(\ell))$. -/
theorem temperingEffRatio_eq {c ℓ : ℝ} (hc : 0 < c) (hℓ : 0 < ℓ) :
    temperingNonrevEff c ℓ / temperingRevEff c ℓ = 1 / (1 - temperingAcc c ℓ) := by
  rw [temperingNonrevEff_eq hc hℓ, temperingRevEff_eq, temperingAcc_apply]
  have hacc_pos : 0 < stdNormalCdf (-c * ℓ / 2) := by
    rw [stdNormalCdf_apply]
    exact TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero _
  have hden : 1 - 2 * stdNormalCdf (-c * ℓ / 2) ≠ 0 := by
    have hlt := temperingAcc_lt_one hc hℓ
    rw [temperingAcc_apply] at hlt
    linarith
  have hrev_ne : 2 * ℓ ^ 2 * stdNormalCdf (-c * ℓ / 2) ≠ 0 := by positivity
  rw [div_div, div_eq_div_iff (mul_ne_zero hden hrev_ne) hden]
  ring

/-- For $c > 0$, as $\ell \searrow 0$, the ratio of non-reversible to reversible tempering
efficiency diverges to $+\infty$. -/
theorem tendsto_temperingEffRatio_nhdsGT_zero {c : ℝ} (hc : 0 < c) :
    Filter.Tendsto (fun ℓ ↦ temperingNonrevEff c ℓ / temperingRevEff c ℓ)
      (𝓝[>] 0) Filter.atTop := by
  have hsub : Filter.Tendsto (fun ℓ ↦ 1 - temperingAcc c ℓ) (𝓝[>] 0) (𝓝 0) := by
    simpa only [sub_self] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_temperingAcc_nhdsGT_zero hc)
  have hpos : ∀ᶠ ℓ in 𝓝[>] (0 : ℝ), 0 < 1 - temperingAcc c ℓ :=
    eventually_nhdsWithin_of_forall fun ℓ hℓ ↦ sub_pos.mpr (temperingAcc_lt_one hc hℓ)
  have hinv : Filter.Tendsto (fun ℓ ↦ (1 - temperingAcc c ℓ)⁻¹) (𝓝[>] 0) Filter.atTop :=
    tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨hsub, hpos⟩)
  refine hinv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ℓ hℓ
  rw [temperingEffRatio_eq hc hℓ, one_div]

end Papers.arxiv_2501_16506

end
