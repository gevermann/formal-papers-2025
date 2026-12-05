module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdelmalek Abdesselam, "Proof of a
   conjecture by Starr and log-concavity for random commuting permutations", arXiv:2506.06894 (v1),
   https://arxiv.org/abs/2506.06894v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.CommutingPermutations
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Order.Monotone.Basic
public import Papers.arxiv_2506_06894.Defs
public import Papers.arxiv_2506_06894.MellinZeta
public import Papers.arxiv_2506_06894.StaircaseZ

import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import TauCeti.Analysis.Analytic.OfScalars
import TauCeti.Analysis.Complex.PowerSeries.FourierCoeff

/-!
# Log-Convexity of $Z_m^{[\ell]}(t)$, Saddle-Point Ratio $h_\ell$, and Double Cauchy Contour

This module formalizes the derivative recurrence and real-analyticity of the descending-staircase
series $Z_m^{[\ell]}(t)$, Lemma 2.4 (strict log-convexity in $m$), the monotonicity, smoothness,
range, and large-$t$ limit of the saddle-point ratio $h_\ell(t)$, and the Bryan--Fulman double
Cauchy contour decomposition of $A(\ell, n, k) / n!$ in Abdelmalek Abdesselam, *Proof of a
conjecture by Starr and log-concavity for random commuting permutations* (`arXiv:2506.06894v1`),
proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2506_06894.hasDerivAt_staircaseZ`,
  `Papers.arxiv_2506_06894.contDiffOn_staircaseZ`: termwise derivative recurrence and
  real-analyticity on $(0, \infty)$ of $Z_m^{[\ell]}$.
- `Papers.arxiv_2506_06894.staircaseZ_sq_lt`,
  `Papers.arxiv_2506_06894.staircaseZ_lt_succ`: Lemma 2.4 strict log-convexity and
  monotonicity in $m$.
- `Papers.arxiv_2506_06894.hasDerivAt_saddleRatio`,
  `Papers.arxiv_2506_06894.strictMonoOn_saddleRatio`,
  `Papers.arxiv_2506_06894.contDiffOn_saddleRatio`,
  `Papers.arxiv_2506_06894.saddleRatio_mem_Ioo`,
  `Papers.arxiv_2506_06894.tendsto_saddleRatio_atTop`: analytic properties of $h_\ell(t)$.
- `Papers.arxiv_2506_06894.saddleQ`, `Papers.arxiv_2506_06894.saddleIntegrand`,
  `Papers.arxiv_2506_06894.saddleIntegral`: saddle-point phase, integrand, and integral.
- `Papers.arxiv_2506_06894.bivariateGenFun_eq_tsum_commutingOrbitCount`,
  `Papers.arxiv_2506_06894.hasFPowerSeriesOnBall_bivariateGenFun`,
  `Papers.arxiv_2506_06894.contourMaxModulus_eq`,
  `Papers.arxiv_2506_06894.saddleIntegrand_eq`,
  `Papers.arxiv_2506_06894.norm_saddleIntegrand_le`,
  `Papers.arxiv_2506_06894.commutingOrbitCount_div_factorial_eq_mul_saddleIntegral`,
  `Papers.arxiv_2506_06894.im_saddleIntegral_eq_zero`: contour maximum modulus and double
  Cauchy integral representation.

## Source correspondence

Source file: `BivariateAsymptoticsV1.tex` (`arXiv:2506.06894v1`):
- Lines 277--336:
  `bivariateGenFun_eq_tsum_commutingOrbitCount`, `hasFPowerSeriesOnBall_bivariateGenFun`,
  `contourMaxModulus_eq`.
- Lines 355--410: `hasDerivAt_staircaseZ`, `saddleQ`, `saddleIntegrand`, `saddleIntegral`,
  `saddleIntegrand_eq`, `norm_saddleIntegrand_le`,
  `commutingOrbitCount_div_factorial_eq_mul_saddleIntegral`.
- Lines 782--840: `staircaseZ_sq_lt`, `hasDerivAt_saddleRatio`,
  `strictMonoOn_saddleRatio`, `contDiffOn_saddleRatio`, `staircaseZ_lt_succ`,
  `saddleRatio_mem_Ioo`, `tendsto_saddleRatio_atTop`.
-/

public section

namespace Papers.arxiv_2506_06894

open Complex Filter Finset MeasureTheory Topology
open scoped ENNReal NNReal

/-! ### Derivative recurrence and real-analyticity of $Z_m^{[\ell]}(t)$ -/

private lemma staircaseZ_term_pos (ℓ : ℕ) (m : ℤ) (t : ℝ) (δ : Fin ℓ → ℕ+) :
    0 < (∏ j : Fin ℓ, ((δ j : ℕ) : ℝ) ^ (m - (j : ℤ) - 1)) *
      Real.exp (-(((∏ j : Fin ℓ, (δ j : ℕ)) : ℕ) : ℝ) * t) :=
  mul_pos (Finset.prod_pos fun j _ ↦ zpow_pos (Nat.cast_pos.mpr (δ j).pos) _)
    (Real.exp_pos _)

private lemma staircaseZ_term_hasDerivAt (ℓ : ℕ) (m : ℤ) (δ : Fin ℓ → ℕ+) (y : ℝ) :
    HasDerivAt
      (fun t : ℝ ↦ (∏ j : Fin ℓ, ((δ j : ℕ) : ℝ) ^ (m - (j : ℤ) - 1)) *
        Real.exp (-(((∏ j : Fin ℓ, (δ j : ℕ)) : ℕ) : ℝ) * t))
      (-((∏ j : Fin ℓ, ((δ j : ℕ) : ℝ) ^ ((m + 1) - (j : ℤ) - 1)) *
        Real.exp (-(((∏ j : Fin ℓ, (δ j : ℕ)) : ℕ) : ℝ) * y))) y := by
  set P : ℕ := ∏ j : Fin ℓ, (δ j : ℕ)
  set c : ℝ := ∏ j : Fin ℓ, ((δ j : ℕ) : ℝ) ^ (m - (j : ℤ) - 1)
  have hexp : HasDerivAt (fun t : ℝ ↦ c * Real.exp (-(P : ℝ) * t))
      (c * (Real.exp (-(P : ℝ) * y) * -(P : ℝ))) y := by
    have hlin : HasDerivAt (fun t : ℝ ↦ -(P : ℝ) * t) (-(P : ℝ)) y := by
      simpa using (hasDerivAt_id y).const_mul (-(P : ℝ))
    exact (hlin.exp).const_mul c
  refine hexp.congr_deriv ?_
  have hP_mul : c * (P : ℝ) = ∏ j : Fin ℓ, ((δ j : ℕ) : ℝ) ^ ((m + 1) - (j : ℤ) - 1) := by
    rw [show (P : ℝ) = ∏ j : Fin ℓ, ((δ j : ℕ) : ℝ) by simp [P],
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hj : ((δ j : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (δ j).ne_zero
    rw [show (m + 1) - (j : ℤ) - 1 = (m - (j : ℤ) - 1) + 1 by ring, zpow_add_one₀ hj]
  rw [show c * (Real.exp (-(P : ℝ) * y) * -(P : ℝ)) = -(c * (P : ℝ) * Real.exp (-(P : ℝ) * y))
    by ring, hP_mul]

/-- Termwise differentiation identity $\frac{\mathrm{d}}{\mathrm{d}t} Z_m^{[\ell]}(t) =
-Z_{m+1}^{[\ell]}(t)$ for all $\ell \in \mathbb{N}$, $m \in \mathbb{Z}$, and $t > 0$. -/
theorem hasDerivAt_staircaseZ (ℓ : ℕ) (m : ℤ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (staircaseZ ℓ m) (-staircaseZ ℓ (m + 1) t) t := by
  set a : ℝ := t / 2
  have ha : 0 < a := by positivity
  have htsum : HasDerivAt
      (fun y : ℝ ↦ ∑' δ : Fin ℓ → ℕ+,
        (∏ j : Fin ℓ, ((δ j : ℕ) : ℝ) ^ (m - (j : ℤ) - 1)) *
          Real.exp (-(((∏ j : Fin ℓ, (δ j : ℕ)) : ℕ) : ℝ) * y))
      (∑' δ : Fin ℓ → ℕ+,
        -((∏ j : Fin ℓ, ((δ j : ℕ) : ℝ) ^ ((m + 1) - (j : ℤ) - 1)) *
          Real.exp (-(((∏ j : Fin ℓ, (δ j : ℕ)) : ℕ) : ℝ) * t))) t := by
    refine hasDerivAt_tsum_of_isPreconnected (summable_staircaseZ_term ℓ (m + 1) ha)
      (isOpen_Ioi (a := a)) isPreconnected_Ioi
      (fun δ y _ ↦ staircaseZ_term_hasDerivAt ℓ m δ y)
      (fun δ y (hy : a < y) ↦ ?_) (half_lt_self ht)
      (summable_staircaseZ_term ℓ m ht) (half_lt_self ht)
    rw [norm_neg, Real.norm_of_nonneg (staircaseZ_term_pos ℓ (m + 1) y δ).le]
    have hcoeff_nn : 0 ≤ ∏ j : Fin ℓ, ((δ j : ℕ) : ℝ) ^ ((m + 1) - (j : ℤ) - 1) :=
      Finset.prod_nonneg fun j _ ↦ zpow_nonneg (Nat.cast_nonneg _) _
    have hP_nn : (0 : ℝ) ≤ ((∏ j : Fin ℓ, (δ j : ℕ) : ℕ) : ℝ) := Nat.cast_nonneg _
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hcoeff_nn
  rw [tsum_neg] at htsum
  simpa only [← staircaseZ_def] using htsum

private lemma norm_staircaseZ_complex_term_le (ℓ : ℕ) (m : ℤ) {a : ℝ} (δ : Fin ℓ → ℕ+)
    {z : ℂ} (hz : a < z.re) :
    ‖(∏ j : Fin ℓ, ((δ j : ℕ) : ℂ) ^ (m - (j : ℤ) - 1)) *
        Complex.exp (-(((∏ j : Fin ℓ, (δ j : ℕ)) : ℕ) : ℂ) * z)‖ ≤
      (∏ j : Fin ℓ, ((δ j : ℕ) : ℝ) ^ (m - (j : ℤ) - 1)) *
        Real.exp (-(((∏ j : Fin ℓ, (δ j : ℕ)) : ℕ) : ℝ) * a) := by
  set P : ℕ := ∏ j : Fin ℓ, (δ j : ℕ)
  rw [norm_mul, norm_prod, Complex.norm_exp]
  have hp : (∏ j : Fin ℓ, ‖((δ j : ℕ) : ℂ) ^ (m - (j : ℤ) - 1)‖) =
      ∏ j : Fin ℓ, ((δ j : ℕ) : ℝ) ^ (m - (j : ℤ) - 1) :=
    Finset.prod_congr rfl fun j _ ↦ by
      rw [norm_zpow, Complex.norm_natCast]
  have hre : (-((P : ℕ) : ℂ) * z).re = -(P : ℝ) * z.re := by simp
  have hcoeff_nn : 0 ≤ ∏ j : Fin ℓ, ((δ j : ℕ) : ℝ) ^ (m - (j : ℤ) - 1) :=
    Finset.prod_nonneg fun j _ ↦ zpow_nonneg (Nat.cast_nonneg _) _
  have hP_nn : (0 : ℝ) ≤ (P : ℝ) := Nat.cast_nonneg _
  rw [hp, hre]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hcoeff_nn

private lemma differentiableOn_staircaseZ_halfplane (ℓ : ℕ) (m : ℤ) {a : ℝ} (ha : 0 < a) :
    DifferentiableOn ℂ
      (fun z : ℂ ↦ ∑' δ : Fin ℓ → ℕ+,
        (∏ j : Fin ℓ, ((δ j : ℕ) : ℂ) ^ (m - (j : ℤ) - 1)) *
          Complex.exp (-(((∏ j : Fin ℓ, (δ j : ℕ)) : ℕ) : ℂ) * z))
      {z : ℂ | a < z.re} := by
  refine Complex.differentiableOn_tsum_of_summable_norm (summable_staircaseZ_term ℓ m ha)
    (fun δ ↦ ?_) (isOpen_lt continuous_const Complex.continuous_re)
    (fun δ z hz ↦ norm_staircaseZ_complex_term_le ℓ m δ hz)
  exact ((differentiable_const _).mul
    (((differentiable_const _).mul differentiable_id).cexp)).differentiableOn

/-- Real-analyticity (hence $C^\infty$ smoothness) of $t \mapsto Z_m^{[\ell]}(t)$ on
$(0, \infty)$. -/
theorem contDiffOn_staircaseZ (ℓ : ℕ) (m : ℤ) : ContDiffOn ℝ ⊤ (staircaseZ ℓ m) (Set.Ioi 0) := by
  rw [(isOpen_Ioi : IsOpen (Set.Ioi (0 : ℝ))).contDiffOn_iff]
  intro t (ht : 0 < t)
  set a : ℝ := t / 2
  have ha : 0 < a := by positivity
  set U : Set ℂ := {z : ℂ | a < z.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  set F : ℂ → ℂ := fun z : ℂ ↦ ∑' δ : Fin ℓ → ℕ+,
    (∏ j : Fin ℓ, ((δ j : ℕ) : ℂ) ^ (m - (j : ℤ) - 1)) *
      Complex.exp (-(((∏ j : Fin ℓ, (δ j : ℕ)) : ℕ) : ℂ) * z)
  have hF_smooth : ContDiffOn ℝ ⊤ F U :=
    ((differentiableOn_staircaseZ_halfplane ℓ m ha).contDiffOn hU_open).restrict_scalars ℝ
  have hF_at : ContDiffAt ℝ ⊤ F (t : ℂ) :=
    hF_smooth.contDiffAt (hU_open.mem_nhds
      (show a < (t : ℂ).re from by rw [Complex.ofReal_re]; exact half_lt_self ht))
  have hreal_smooth : ContDiffAt ℝ ⊤ (fun y : ℝ ↦ (F (y : ℂ)).re) t :=
    Complex.reCLM.contDiff.contDiffAt.comp t (hF_at.comp t Complex.ofRealCLM.contDiff.contDiffAt)
  refine hreal_smooth.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ht] with y (hy : 0 < y)
  have hcast : ∀ δ : Fin ℓ → ℕ+,
      (((∏ j : Fin ℓ, ((δ j : ℕ) : ℝ) ^ (m - (j : ℤ) - 1)) *
        Real.exp (-(((∏ j : Fin ℓ, (δ j : ℕ)) : ℕ) : ℝ) * y) : ℝ) : ℂ) =
      (∏ j : Fin ℓ, ((δ j : ℕ) : ℂ) ^ (m - (j : ℤ) - 1)) *
        Complex.exp (-(((∏ j : Fin ℓ, (δ j : ℕ)) : ℕ) : ℂ) * (y : ℂ)) := fun δ ↦ by
    rw [Complex.ofReal_mul, Complex.ofReal_prod, Complex.ofReal_exp]
    congr 1
    · exact Finset.prod_congr rfl fun j _ ↦ by rw [Complex.ofReal_zpow, Complex.ofReal_natCast]
    · push_cast; ring_nf
  have hF_eq : F (y : ℂ) = (staircaseZ ℓ m y : ℂ) := by
    rw [staircaseZ_def, Complex.ofReal_tsum]
    exact tsum_congr (fun δ ↦ (hcast δ).symm)
  rw [hF_eq, Complex.ofReal_re]

/-! ### Lemma 2.4: strict log-convexity and monotonicity in $m$ -/

private lemma staircaseZ_double_symm_aux (ℓ : ℕ) (m : ℤ) {t : ℝ} (ht : 0 < t) :
    (staircaseZ ℓ (m + 1) t * staircaseZ ℓ (m - 1) t - staircaseZ ℓ m t ^ 2 =
      (1 / 2 : ℝ) * ∑' p : (Fin ℓ → ℕ+) × (Fin ℓ → ℕ+),
        (∏ j : Fin ℓ, ((p.1 j : ℕ) : ℝ) ^ (m - 1 - (j : ℤ) - 1)) *
          (∏ j : Fin ℓ, ((p.2 j : ℕ) : ℝ) ^ (m - 1 - (j : ℤ) - 1)) *
          Real.exp (-(((∏ j : Fin ℓ, (p.1 j : ℕ)) : ℕ) : ℝ) * t -
            (((∏ j : Fin ℓ, (p.2 j : ℕ)) : ℕ) : ℝ) * t) *
          ((((∏ j : Fin ℓ, (p.1 j : ℕ)) : ℕ) : ℝ) -
            (((∏ j : Fin ℓ, (p.2 j : ℕ)) : ℕ) : ℝ)) ^ 2) ∧
    Summable fun p : (Fin ℓ → ℕ+) × (Fin ℓ → ℕ+) ↦
      (∏ j : Fin ℓ, ((p.1 j : ℕ) : ℝ) ^ (m - 1 - (j : ℤ) - 1)) *
        (∏ j : Fin ℓ, ((p.2 j : ℕ) : ℝ) ^ (m - 1 - (j : ℤ) - 1)) *
        Real.exp (-(((∏ j : Fin ℓ, (p.1 j : ℕ)) : ℕ) : ℝ) * t -
          (((∏ j : Fin ℓ, (p.2 j : ℕ)) : ℕ) : ℝ) * t) *
        ((((∏ j : Fin ℓ, (p.1 j : ℕ)) : ℕ) : ℝ) -
          (((∏ j : Fin ℓ, (p.2 j : ℕ)) : ℕ) : ℝ)) ^ 2 := by
  let w : (Fin ℓ → ℕ+) → ℝ := fun δ ↦ ∏ j : Fin ℓ, ((δ j : ℕ) : ℝ) ^ (m - 1 - (j : ℤ) - 1)
  let P : (Fin ℓ → ℕ+) → ℝ := fun δ ↦ ((∏ j : Fin ℓ, (δ j : ℕ) : ℕ) : ℝ)
  let b : (Fin ℓ → ℕ+) → ℝ := fun δ ↦ w δ * Real.exp (-P δ * t)
  have hb_sum : Summable b := summable_staircaseZ_term ℓ (m - 1) ht
  have hb_mul : ∀ (k : ℤ) (δ : Fin ℓ → ℕ+),
      (∏ j : Fin ℓ, ((δ j : ℕ) : ℝ) ^ (m + k - (j : ℤ) - 1)) *
        Real.exp (-(((∏ j : Fin ℓ, (δ j : ℕ)) : ℕ) : ℝ) * t) =
        P δ ^ (k + 1) * b δ := fun k δ ↦ by
    have hP : P δ ^ (k + 1) = ∏ j : Fin ℓ, ((δ j : ℕ) : ℝ) ^ (k + 1) := by
      simp [P, Finset.prod_zpow]
    have hw : P δ ^ (k + 1) * w δ =
        ∏ j : Fin ℓ, ((δ j : ℕ) : ℝ) ^ (m + k - (j : ℤ) - 1) := by
      rw [hP, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      have hj : ((δ j : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (δ j).ne_zero
      rw [mul_comm, ← zpow_add₀ hj]; congr 1; ring
    dsimp only [b, P]; rw [← mul_assoc, hw]
  have hb_succ_pt : ∀ δ : Fin ℓ → ℕ+,
      (∏ j : Fin ℓ, ((δ j : ℕ) : ℝ) ^ ((m + 1) - (j : ℤ) - 1)) *
        Real.exp (-(((∏ j : Fin ℓ, (δ j : ℕ)) : ℕ) : ℝ) * t) = P δ ^ 2 * b δ := fun δ ↦ by
    have h := hb_mul 1 δ
    rw [show (1 : ℤ) + 1 = 2 by rfl, zpow_two, ← sq] at h
    exact h
  have hb_mid_pt : ∀ δ : Fin ℓ → ℕ+,
      (∏ j : Fin ℓ, ((δ j : ℕ) : ℝ) ^ (m - (j : ℤ) - 1)) *
        Real.exp (-(((∏ j : Fin ℓ, (δ j : ℕ)) : ℕ) : ℝ) * t) = P δ * b δ := fun δ ↦ by
    have h := hb_mul 0 δ
    rw [add_zero, zero_add, zpow_one] at h
    exact h
  have hb_succ : Summable (fun δ ↦ P δ ^ 2 * b δ) :=
    (summable_staircaseZ_term ℓ (m + 1) ht).congr hb_succ_pt
  have hb_mid : Summable (fun δ ↦ P δ * b δ) :=
    (summable_staircaseZ_term ℓ m ht).congr hb_mid_pt
  have hprod_cross : Summable (fun p : (Fin ℓ → ℕ+) × (Fin ℓ → ℕ+) ↦
      (P p.1 ^ 2 * b p.1) * b p.2) :=
    hb_succ.mul_of_nonneg hb_sum
      (fun δ ↦ mul_nonneg (sq_nonneg _) (staircaseZ_term_pos ℓ (m - 1) t δ).le)
      (fun δ ↦ (staircaseZ_term_pos ℓ (m - 1) t δ).le)
  have hprod_sq : Summable (fun p : (Fin ℓ → ℕ+) × (Fin ℓ → ℕ+) ↦
      (P p.1 * b p.1) * (P p.2 * b p.2)) :=
    hb_mid.mul_of_nonneg hb_mid
      (fun δ ↦ mul_nonneg (Nat.cast_nonneg _) (staircaseZ_term_pos ℓ (m - 1) t δ).le)
      (fun δ ↦ mul_nonneg (Nat.cast_nonneg _) (staircaseZ_term_pos ℓ (m - 1) t δ).le)
  have hprod_swap : Summable (fun p : (Fin ℓ → ℕ+) × (Fin ℓ → ℕ+) ↦
      b p.1 * (P p.2 ^ 2 * b p.2)) :=
    (Equiv.prodComm (Fin ℓ → ℕ+) (Fin ℓ → ℕ+)).summable_iff.mp <| hprod_cross.congr fun p ↦ by
      simp only [Function.comp_def, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]; ring
  have hterm_eq : ∀ p : (Fin ℓ → ℕ+) × (Fin ℓ → ℕ+),
      ((P p.1 ^ 2 * b p.1) * b p.2 - (P p.1 * b p.1) * (P p.2 * b p.2)) +
        (b p.1 * (P p.2 ^ 2 * b p.2) - (P p.1 * b p.1) * (P p.2 * b p.2)) =
        w p.1 * w p.2 * Real.exp (-P p.1 * t - P p.2 * t) * (P p.1 - P p.2) ^ 2 := fun p ↦ by
    have hexp : Real.exp (-P p.1 * t) * Real.exp (-P p.2 * t) =
        Real.exp (-P p.1 * t - P p.2 * t) := by rw [← Real.exp_add]; ring_nf
    dsimp only [b]
    linear_combination (w p.1 * w p.2 * (P p.1 - P p.2) ^ 2) * hexp
  have hsum_symm : Summable (fun p : (Fin ℓ → ℕ+) × (Fin ℓ → ℕ+) ↦
      w p.1 * w p.2 * Real.exp (-P p.1 * t - P p.2 * t) * (P p.1 - P p.2) ^ 2) :=
    ((hprod_cross.sub hprod_sq).add (hprod_swap.sub hprod_sq)).congr hterm_eq
  refine ⟨?_, hsum_symm⟩
  have hZ_succ_eq : staircaseZ ℓ (m + 1) t = ∑' δ : Fin ℓ → ℕ+, P δ ^ 2 * b δ := by
    rw [staircaseZ_def]
    exact tsum_congr hb_succ_pt
  have hZ_mid_eq : staircaseZ ℓ m t = ∑' δ : Fin ℓ → ℕ+, P δ * b δ := by
    rw [staircaseZ_def]
    exact tsum_congr hb_mid_pt
  have hZ_cross : staircaseZ ℓ (m + 1) t * staircaseZ ℓ (m - 1) t =
      ∑' p : (Fin ℓ → ℕ+) × (Fin ℓ → ℕ+), (P p.1 ^ 2 * b p.1) * b p.2 := by
    rw [hZ_succ_eq, staircaseZ_def]
    exact hb_succ.tsum_mul_tsum hb_sum hprod_cross
  have hZ_sq : staircaseZ ℓ m t ^ 2 =
      ∑' p : (Fin ℓ → ℕ+) × (Fin ℓ → ℕ+), (P p.1 * b p.1) * (P p.2 * b p.2) := by
    rw [sq, hZ_mid_eq]
    exact hb_mid.tsum_mul_tsum hb_mid hprod_sq
  have hswap : (∑' p : (Fin ℓ → ℕ+) × (Fin ℓ → ℕ+), (P p.1 ^ 2 * b p.1) * b p.2) =
      ∑' p : (Fin ℓ → ℕ+) × (Fin ℓ → ℕ+), b p.1 * (P p.2 ^ 2 * b p.2) := by
    rw [← (Equiv.prodComm (Fin ℓ → ℕ+) (Fin ℓ → ℕ+)).tsum_eq]
    exact tsum_congr fun p ↦ by simp; ring
  have hsum_12 :
      (∑' p : (Fin ℓ → ℕ+) × (Fin ℓ → ℕ+),
        ((P p.1 ^ 2 * b p.1) * b p.2 - (P p.1 * b p.1) * (P p.2 * b p.2))) =
      (∑' p : (Fin ℓ → ℕ+) × (Fin ℓ → ℕ+), (P p.1 ^ 2 * b p.1) * b p.2) -
        (∑' p : (Fin ℓ → ℕ+) × (Fin ℓ → ℕ+), (P p.1 * b p.1) * (P p.2 * b p.2)) :=
    hprod_cross.tsum_sub hprod_sq
  have hsum_32 :
      (∑' p : (Fin ℓ → ℕ+) × (Fin ℓ → ℕ+),
        (b p.1 * (P p.2 ^ 2 * b p.2) - (P p.1 * b p.1) * (P p.2 * b p.2))) =
      (∑' p : (Fin ℓ → ℕ+) × (Fin ℓ → ℕ+), b p.1 * (P p.2 ^ 2 * b p.2)) -
        (∑' p : (Fin ℓ → ℕ+) × (Fin ℓ → ℕ+), (P p.1 * b p.1) * (P p.2 * b p.2)) :=
    hprod_swap.tsum_sub hprod_sq
  have hsum_add :
      (∑' p : (Fin ℓ → ℕ+) × (Fin ℓ → ℕ+),
        (((P p.1 ^ 2 * b p.1) * b p.2 - (P p.1 * b p.1) * (P p.2 * b p.2)) +
          (b p.1 * (P p.2 ^ 2 * b p.2) - (P p.1 * b p.1) * (P p.2 * b p.2)))) =
      (∑' p : (Fin ℓ → ℕ+) × (Fin ℓ → ℕ+),
        ((P p.1 ^ 2 * b p.1) * b p.2 - (P p.1 * b p.1) * (P p.2 * b p.2))) +
        (∑' p : (Fin ℓ → ℕ+) × (Fin ℓ → ℕ+),
          (b p.1 * (P p.2 ^ 2 * b p.2) - (P p.1 * b p.1) * (P p.2 * b p.2))) :=
    (hprod_cross.sub hprod_sq).tsum_add (hprod_swap.sub hprod_sq)
  have hdouble : 2 * (staircaseZ ℓ (m + 1) t * staircaseZ ℓ (m - 1) t - staircaseZ ℓ m t ^ 2) =
      ∑' p : (Fin ℓ → ℕ+) × (Fin ℓ → ℕ+),
        w p.1 * w p.2 * Real.exp (-P p.1 * t - P p.2 * t) * (P p.1 - P p.2) ^ 2 := by
    rw [← tsum_congr hterm_eq, hsum_add, hsum_12, hsum_32, ← hswap, ← hZ_cross, ← hZ_sq]
    ring
  have hhalf : staircaseZ ℓ (m + 1) t * staircaseZ ℓ (m - 1) t - staircaseZ ℓ m t ^ 2 =
      (1 / 2 : ℝ) *
        (2 * (staircaseZ ℓ (m + 1) t * staircaseZ ℓ (m - 1) t - staircaseZ ℓ m t ^ 2)) := by
    ring
  rw [hhalf, hdouble]

/-- **Lemma 2.4** (`convexlem`): strict log-convexity of $m \mapsto Z_m^{[\ell]}(t)$ for every
$\ell \ge 1$, $m \in \mathbb{Z}$, and $t > 0$:
$Z_m^{[\ell]}(t)^2 < Z_{m-1}^{[\ell]}(t) Z_{m+1}^{[\ell]}(t)$. -/
theorem staircaseZ_sq_lt {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (m : ℤ) {t : ℝ} (ht : 0 < t) :
    staircaseZ ℓ m t ^ 2 < staircaseZ ℓ (m - 1) t * staircaseZ ℓ (m + 1) t := by
  obtain ⟨hsymm, hs⟩ := staircaseZ_double_symm_aux ℓ m ht
  let f : (Fin ℓ → ℕ+) × (Fin ℓ → ℕ+) → ℝ := fun p ↦
    (∏ j : Fin ℓ, ((p.1 j : ℕ) : ℝ) ^ (m - 1 - (j : ℤ) - 1)) *
      (∏ j : Fin ℓ, ((p.2 j : ℕ) : ℝ) ^ (m - 1 - (j : ℤ) - 1)) *
      Real.exp (-(((∏ j : Fin ℓ, (p.1 j : ℕ)) : ℕ) : ℝ) * t -
        (((∏ j : Fin ℓ, (p.2 j : ℕ)) : ℕ) : ℝ) * t) *
      ((((∏ j : Fin ℓ, (p.1 j : ℕ)) : ℕ) : ℝ) -
        (((∏ j : Fin ℓ, (p.2 j : ℕ)) : ℕ) : ℝ)) ^ 2
  let p₀ : (Fin ℓ → ℕ+) × (Fin ℓ → ℕ+) := (fun _ ↦ 2, fun _ ↦ 1)
  have hf_nn : ∀ p, 0 ≤ f p := fun p ↦ by
    refine mul_nonneg (mul_nonneg (mul_nonneg ?_ ?_) (Real.exp_pos _).le) (sq_nonneg _)
    · exact Finset.prod_nonneg fun j _ ↦ zpow_nonneg (Nat.cast_nonneg _) _
    · exact Finset.prod_nonneg fun j _ ↦ zpow_nonneg (Nat.cast_nonneg _) _
  have hf_p0 : 0 < f p₀ := by
    refine mul_pos (mul_pos (mul_pos ?_ ?_) (Real.exp_pos _)) ?_
    · exact Finset.prod_pos fun j _ ↦ zpow_pos (by norm_num) _
    · exact Finset.prod_pos fun j _ ↦ zpow_pos (by norm_num) _
    · have hprod1 : (((∏ j : Fin ℓ, (p₀.1 j : ℕ)) : ℕ) : ℝ) = (2 : ℝ) ^ ℓ := by
        simp [p₀]
      have hprod2 : (((∏ j : Fin ℓ, (p₀.2 j : ℕ)) : ℕ) : ℝ) = 1 := by
        simp [p₀]
      have hpow_gt : (1 : ℝ) < (2 : ℝ) ^ ℓ := one_lt_pow₀ (by norm_num) (by omega)
      rw [hprod1, hprod2]
      exact sq_pos_of_pos (sub_pos.mpr hpow_gt)
  have htsum_pos : 0 < ∑' p, f p := lt_of_lt_of_le hf_p0 (hs.le_tsum p₀ fun p _ ↦ hf_nn p)
  have hdiff_pos :
      0 < staircaseZ ℓ (m + 1) t * staircaseZ ℓ (m - 1) t - staircaseZ ℓ m t ^ 2 := by
    rw [hsymm]; exact mul_pos (by norm_num) htsum_pos
  linarith [mul_comm (staircaseZ ℓ (m + 1) t) (staircaseZ ℓ (m - 1) t)]

/-- Strict monotonicity $Z_m^{[\ell]}(t) < Z_{m+1}^{[\ell]}(t)$ for all $\ell \ge 1$,
$m \in \mathbb{Z}$, and $t > 0$. -/
theorem staircaseZ_lt_succ {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (m : ℤ) {t : ℝ} (ht : 0 < t) :
    staircaseZ ℓ m t < staircaseZ ℓ (m + 1) t := by
  let f : (Fin ℓ → ℕ+) → ℝ := fun δ ↦
    (∏ j : Fin ℓ, ((δ j : ℕ) : ℝ) ^ (m - (j : ℤ) - 1)) *
      Real.exp (-(((∏ j : Fin ℓ, (δ j : ℕ)) : ℕ) : ℝ) * t)
  let g : (Fin ℓ → ℕ+) → ℝ := fun δ ↦
    (∏ j : Fin ℓ, ((δ j : ℕ) : ℝ) ^ ((m + 1) - (j : ℤ) - 1)) *
      Real.exp (-(((∏ j : Fin ℓ, (δ j : ℕ)) : ℕ) : ℝ) * t)
  have hfg : ∀ δ, f δ ≤ g δ := fun δ ↦ by
    dsimp only [f, g]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    have hprod_le : ∀ s : Finset (Fin ℓ),
        (∏ j ∈ s, ((δ j : ℕ) : ℝ) ^ (m - (j : ℤ) - 1)) ≤
          ∏ j ∈ s, ((δ j : ℕ) : ℝ) ^ ((m + 1) - (j : ℤ) - 1) := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert j s hj ih =>
        rw [Finset.prod_insert hj, Finset.prod_insert hj]
        exact mul_le_mul (zpow_le_zpow_right₀ (Nat.one_le_cast.mpr (δ j).pos) (by omega)) ih
          (Finset.prod_nonneg fun i _ ↦ zpow_nonneg (Nat.cast_nonneg _) _)
          (zpow_nonneg (Nat.cast_nonneg _) _)
    exact hprod_le Finset.univ
  let j₀ : Fin ℓ := ⟨0, by omega⟩
  let δ₁ : Fin ℓ → ℕ+ := fun j ↦ if j = j₀ then 2 else 1
  have hlt : f δ₁ < g δ₁ := by
    dsimp only [f, g]
    refine mul_lt_mul_of_pos_right ?_ (Real.exp_pos _)
    have hprod_f : (∏ j : Fin ℓ, ((δ₁ j : ℕ) : ℝ) ^ (m - (j : ℤ) - 1)) =
        (2 : ℝ) ^ (m - (j₀ : ℤ) - 1) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)]
      have hrest : (∏ j ∈ Finset.univ.erase j₀, ((δ₁ j : ℕ) : ℝ) ^ (m - (j : ℤ) - 1)) = 1 :=
        Finset.prod_eq_one fun j hj ↦ by
          have hne : j ≠ j₀ := (Finset.mem_erase.mp hj).1
          simp [δ₁, hne]
      simp [δ₁, hrest]
    have hprod_g : (∏ j : Fin ℓ, ((δ₁ j : ℕ) : ℝ) ^ ((m + 1) - (j : ℤ) - 1)) =
        (2 : ℝ) ^ ((m + 1) - (j₀ : ℤ) - 1) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)]
      have hrest : (∏ j ∈ Finset.univ.erase j₀, ((δ₁ j : ℕ) : ℝ) ^ ((m + 1) - (j : ℤ) - 1)) = 1 :=
        Finset.prod_eq_one fun j hj ↦ by
          have hne : j ≠ j₀ := (Finset.mem_erase.mp hj).1
          simp [δ₁, hne]
      simp [δ₁, hrest]
    rw [hprod_f, hprod_g, show (m + 1) - (j₀ : ℤ) - 1 = (m - (j₀ : ℤ) - 1) + 1 by ring,
      zpow_add_one₀ (by norm_num)]
    have hpos : 0 < (2 : ℝ) ^ (m - (j₀ : ℤ) - 1) := zpow_pos (by norm_num) _
    linarith
  have hsf : Summable f := summable_staircaseZ_term ℓ m ht
  have hsg : Summable g := summable_staircaseZ_term ℓ (m + 1) ht
  have hdiff : 0 < g δ₁ - f δ₁ := sub_pos.mpr hlt
  have hle_diff : g δ₁ - f δ₁ ≤ ∑' δ, (g δ - f δ) :=
    (hsg.sub hsf).le_tsum δ₁ fun δ _ ↦ sub_nonneg.mpr (hfg δ)
  have hsum_pos : 0 < staircaseZ ℓ (m + 1) t - staircaseZ ℓ m t := by
    rw [staircaseZ_def, staircaseZ_def, ← hsg.tsum_sub hsf]
    exact lt_of_lt_of_le hdiff hle_diff
  linarith

/-! ### Saddle-point ratio $h_\ell(t)$: derivative, strict monotonicity, range, and limit -/

/-- Derivative of $h_\ell(t) = (\ell - 1)\, Z_{\ell - 1}^{[\ell]}(t) / Z_\ell^{[\ell]}(t)$ for
$\ell \ge 2$ and $t > 0$. -/
theorem hasDerivAt_saddleRatio {ℓ : ℕ} (_hℓ : 2 ≤ ℓ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (saddleRatio ℓ)
      (((ℓ : ℝ) - 1) * (staircaseZ ℓ ((ℓ : ℤ) + 1) t * staircaseZ ℓ ((ℓ : ℤ) - 1) t -
        staircaseZ ℓ (ℓ : ℤ) t ^ 2) / staircaseZ ℓ (ℓ : ℤ) t ^ 2) t := by
  have hnum : HasDerivAt (fun x : ℝ ↦ ((ℓ : ℝ) - 1) * staircaseZ ℓ ((ℓ : ℤ) - 1) x)
      (((ℓ : ℝ) - 1) * (-staircaseZ ℓ (ℓ : ℤ) t)) t := by
    simpa [show ((ℓ : ℤ) - 1) + 1 = (ℓ : ℤ) by ring] using
      (hasDerivAt_staircaseZ ℓ ((ℓ : ℤ) - 1) ht).const_mul ((ℓ : ℝ) - 1)
  have hden : HasDerivAt (staircaseZ ℓ (ℓ : ℤ)) (-staircaseZ ℓ ((ℓ : ℤ) + 1) t) t :=
    hasDerivAt_staircaseZ ℓ (ℓ : ℤ) ht
  have hpos : staircaseZ ℓ (ℓ : ℤ) t ≠ 0 := (staircaseZ_pos (ℓ := ℓ) (ℓ : ℤ) ht).ne'
  have hdiv := hnum.div hden hpos
  have heq : ((fun x : ℝ ↦ ((ℓ : ℝ) - 1) * staircaseZ ℓ ((ℓ : ℤ) - 1) x) /
      staircaseZ ℓ (ℓ : ℤ)) = saddleRatio ℓ := funext fun x ↦ by
    simp only [Pi.div_apply, saddleRatio_apply]
  rw [heq] at hdiv
  refine hdiv.congr_deriv ?_
  ring

/-- Strict monotonicity of $h_\ell$ on $(0, \infty)$ for $\ell \ge 2$. -/
theorem strictMonoOn_saddleRatio {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    StrictMonoOn (saddleRatio ℓ) (Set.Ioi 0) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ioi (0 : ℝ))
    (f' := fun t ↦ ((ℓ : ℝ) - 1) * (staircaseZ ℓ ((ℓ : ℤ) + 1) t *
      staircaseZ ℓ ((ℓ : ℤ) - 1) t - staircaseZ ℓ (ℓ : ℤ) t ^ 2) /
      staircaseZ ℓ (ℓ : ℤ) t ^ 2) ?_ ?_ ?_
  · exact fun t (ht : 0 < t) ↦
      (hasDerivAt_saddleRatio hℓ ht).continuousAt.continuousWithinAt
  · intro t ht
    rw [interior_Ioi] at ht
    exact (hasDerivAt_saddleRatio hℓ ht).hasDerivWithinAt
  · intro t ht
    rw [interior_Ioi] at ht
    have hℓ1 : 1 ≤ ℓ := by omega
    have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
      linarith
    have hsq : staircaseZ ℓ (ℓ : ℤ) t ^ 2 <
        staircaseZ ℓ ((ℓ : ℤ) - 1) t * staircaseZ ℓ ((ℓ : ℤ) + 1) t :=
      staircaseZ_sq_lt hℓ1 (ℓ : ℤ) ht
    have hnum_pos : 0 < staircaseZ ℓ ((ℓ : ℤ) + 1) t * staircaseZ ℓ ((ℓ : ℤ) - 1) t -
        staircaseZ ℓ (ℓ : ℤ) t ^ 2 := by
      linarith [mul_comm (staircaseZ ℓ ((ℓ : ℤ) + 1) t) (staircaseZ ℓ ((ℓ : ℤ) - 1) t)]
    exact div_pos (mul_pos hℓ_pos hnum_pos)
      (pow_pos (staircaseZ_pos (ℓ := ℓ) (ℓ : ℤ) ht) 2)

/-- Real-analyticity (hence $C^\infty$ smoothness) of $h_\ell$ on $(0, \infty)$ for
$\ell \ge 2$. -/
theorem contDiffOn_saddleRatio {ℓ : ℕ} (_hℓ : 2 ≤ ℓ) :
    ContDiffOn ℝ ⊤ (saddleRatio ℓ) (Set.Ioi 0) := by
  have hnum : ContDiffOn ℝ ⊤ (fun t : ℝ ↦ ((ℓ : ℝ) - 1) * staircaseZ ℓ ((ℓ : ℤ) - 1) t)
      (Set.Ioi 0) :=
    contDiffOn_const.mul (contDiffOn_staircaseZ ℓ ((ℓ : ℤ) - 1))
  have hden := contDiffOn_staircaseZ ℓ (ℓ : ℤ)
  have hdiv := hnum.div hden fun t (ht : 0 < t) ↦ (staircaseZ_pos (ℓ := ℓ) (ℓ : ℤ) ht).ne'
  refine hdiv.congr fun t _ ↦ ?_
  simp only [Pi.div_apply, saddleRatio_apply]

/-- Range containment $h_\ell(t) \in (0, \ell - 1)$ for all $\ell \ge 2$ and $t > 0$. -/
theorem saddleRatio_mem_Ioo {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {t : ℝ} (ht : 0 < t) :
    saddleRatio ℓ t ∈ Set.Ioo 0 ((ℓ : ℝ) - 1) := by
  have hℓ1 : 1 ≤ ℓ := by omega
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
    linarith
  have hden_pos : 0 < staircaseZ ℓ (ℓ : ℤ) t := staircaseZ_pos (ℓ := ℓ) (ℓ : ℤ) ht
  have hnum_pos : 0 < staircaseZ ℓ ((ℓ : ℤ) - 1) t :=
    staircaseZ_pos (ℓ := ℓ) ((ℓ : ℤ) - 1) ht
  have hlt : staircaseZ ℓ ((ℓ : ℤ) - 1) t < staircaseZ ℓ (ℓ : ℤ) t := by
    simpa [show ((ℓ : ℤ) - 1) + 1 = (ℓ : ℤ) by ring] using
      staircaseZ_lt_succ hℓ1 ((ℓ : ℤ) - 1) ht
  rw [saddleRatio_apply, Set.mem_Ioo]
  refine ⟨div_pos (mul_pos hℓ_pos hnum_pos) hden_pos, ?_⟩
  rw [div_lt_iff₀ hden_pos]
  exact mul_lt_mul_of_pos_left hlt hℓ_pos

/-- Large-$t$ limit $\lim_{t \to \infty} h_\ell(t) = \ell - 1$ for every $\ell \ge 2$. -/
theorem tendsto_saddleRatio_atTop {ℓ : ℕ} (_hℓ : 2 ≤ ℓ) :
    Tendsto (saddleRatio ℓ) atTop (𝓝 ((ℓ : ℝ) - 1)) := by
  have hnum := tendsto_staircaseZ_mul_exp_atTop ℓ ((ℓ : ℤ) - 1)
  have hden := tendsto_staircaseZ_mul_exp_atTop ℓ (ℓ : ℤ)
  have hquot := (hnum.div hden one_ne_zero).const_mul ((ℓ : ℝ) - 1)
  simp only [div_one, mul_one] at hquot
  refine hquot.congr' ?_
  filter_upwards [eventually_atTop.mpr ⟨0, fun _ ht ↦ ht⟩] with t _
  have hexp : Real.exp t ≠ 0 := (Real.exp_pos t).ne'
  simp only [Pi.div_apply, saddleRatio_apply]
  field_simp [hexp]

/-! ### Double Cauchy contour decomposition and contour maximum modulus -/

/-- Complex phase exponent $Q_{n,k}^{[\ell]}(t, \rho, \theta, \omega)$ on the contour
$|z| = e^{-t}, |x| = \rho$. -/
noncomputable def saddleQ (ℓ n k : ℕ) (t ρ θ ω : ℝ) : ℂ :=
  Complex.I * (n : ℂ) * (θ : ℂ) + Complex.I * (k : ℂ) * (ω : ℂ) +
    (ρ : ℂ) * ∑' δ : Fin ℓ → ℕ+,
      (∏ j : Fin ℓ, ((δ j : ℕ) : ℂ) ^ ((ℓ : ℤ) - 2 - (j : ℤ))) *
        Complex.exp (-(((∏ j : Fin ℓ, (δ j : ℕ)) : ℕ) : ℂ) * (t : ℂ)) *
        (1 - Complex.exp (Complex.I *
          ((ω : ℂ) + (((∏ j : Fin ℓ, (δ j : ℕ)) : ℕ) : ℂ) * (θ : ℂ))))

theorem saddleQ_def (ℓ n k : ℕ) (t ρ : ℝ) :
    saddleQ ℓ n k t ρ = fun θ ω : ℝ ↦
      Complex.I * (n : ℂ) * (θ : ℂ) + Complex.I * (k : ℂ) * (ω : ℂ) +
        (ρ : ℂ) * ∑' δ : Fin ℓ → ℕ+,
          (∏ j : Fin ℓ, ((δ j : ℕ) : ℂ) ^ ((ℓ : ℤ) - 2 - (j : ℤ))) *
            Complex.exp (-(((∏ j : Fin ℓ, (δ j : ℕ)) : ℕ) : ℂ) * (t : ℂ)) *
            (1 - Complex.exp (Complex.I *
              ((ω : ℂ) + (((∏ j : Fin ℓ, (δ j : ℕ)) : ℕ) : ℂ) * (θ : ℂ)))) := by rfl

@[simp]
theorem saddleQ_apply (ℓ n k : ℕ) (t ρ θ ω : ℝ) :
    saddleQ ℓ n k t ρ θ ω =
      Complex.I * (n : ℂ) * (θ : ℂ) + Complex.I * (k : ℂ) * (ω : ℂ) +
        (ρ : ℂ) * ∑' δ : Fin ℓ → ℕ+,
          (∏ j : Fin ℓ, ((δ j : ℕ) : ℂ) ^ ((ℓ : ℤ) - 2 - (j : ℤ))) *
            Complex.exp (-(((∏ j : Fin ℓ, (δ j : ℕ)) : ℕ) : ℂ) * (t : ℂ)) *
            (1 - Complex.exp (Complex.I *
              ((ω : ℂ) + (((∏ j : Fin ℓ, (δ j : ℕ)) : ℕ) : ℂ) * (θ : ℂ)))) := by rfl

/-- Normalized integrand $\mathcal{I}_{n,k}^{[\ell]}(t, \rho, \theta, \omega) :=
\exp(-Q_{n,k}^{[\ell]}(t, \rho, \theta, \omega))$. -/
noncomputable def saddleIntegrand (ℓ n k : ℕ) (t ρ θ ω : ℝ) : ℂ :=
  Complex.exp (-saddleQ ℓ n k t ρ θ ω)

theorem saddleIntegrand_def (ℓ n k : ℕ) (t ρ : ℝ) :
    saddleIntegrand ℓ n k t ρ = fun θ ω : ℝ ↦ Complex.exp (-saddleQ ℓ n k t ρ θ ω) := by rfl

@[simp]
theorem saddleIntegrand_apply (ℓ n k : ℕ) (t ρ θ ω : ℝ) :
    saddleIntegrand ℓ n k t ρ θ ω = Complex.exp (-saddleQ ℓ n k t ρ θ ω) := by rfl

/-- Normalized saddle-point double integral
$$\mathscr{I}_{n,k}^{[\ell]}(t, \rho) :=
\frac{1}{(2\pi)^2}\int_{-\pi}^\pi\int_{-\pi}^\pi
  \mathcal{I}_{n,k}^{[\ell]}(t, \rho, \theta, \omega)\,\mathrm{d}\omega\,\mathrm{d}\theta.$$ -/
noncomputable def saddleIntegral (ℓ n k : ℕ) (t ρ : ℝ) : ℂ :=
  ((2 * Real.pi : ℂ)⁻¹ * (2 * Real.pi : ℂ)⁻¹) *
    ∫ θ in (-Real.pi)..Real.pi, ∫ ω in (-Real.pi)..Real.pi, saddleIntegrand ℓ n k t ρ θ ω

theorem saddleIntegral_def (ℓ n k : ℕ) :
    saddleIntegral ℓ n k = fun t ρ : ℝ ↦
      ((2 * Real.pi : ℂ)⁻¹ * (2 * Real.pi : ℂ)⁻¹) *
        ∫ θ in (-Real.pi)..Real.pi,
          ∫ ω in (-Real.pi)..Real.pi, saddleIntegrand ℓ n k t ρ θ ω := by rfl

@[simp]
theorem saddleIntegral_apply (ℓ n k : ℕ) (t ρ : ℝ) :
    saddleIntegral ℓ n k t ρ =
      ((2 * Real.pi : ℂ)⁻¹ * (2 * Real.pi : ℂ)⁻¹) *
        ∫ θ in (-Real.pi)..Real.pi,
          ∫ ω in (-Real.pi)..Real.pi, saddleIntegrand ℓ n k t ρ θ ω := by rfl

private lemma logGenFun_exp_neg_eq (ℓ : ℕ) {t : ℝ} (ht : 0 < t) :
    logGenFun ℓ (Complex.exp (-(t : ℂ))) = (staircaseZ ℓ ((ℓ : ℤ) - 1) t : ℂ) := by
  rw [logGenFun_def, ofReal_staircaseZ ℓ ((ℓ : ℤ) - 1) ht, multiZ_def]
  refine tsum_congr fun δ ↦ ?_
  set P : ℕ := ∏ j : Fin ℓ, (δ j : ℕ)
  have h1 : (∏ j : Fin ℓ, ((δ j : ℕ) : ℂ) ^ ((ℓ : ℤ) - 2 - (j : ℤ))) =
      ∏ j : Fin ℓ, ((δ j : ℕ) : ℂ) ^ (((((ℓ : ℤ) - 1 : ℤ) - (j : ℤ) : ℤ) : ℂ) - 1) := by
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [show (((((ℓ : ℤ) - 1 : ℤ) - (j : ℤ) : ℤ) : ℂ) - 1) = (((ℓ : ℤ) - 2 - (j : ℤ) : ℤ) : ℂ)
      by push_cast; ring, Complex.cpow_intCast]
  have h2 : Complex.exp (-(t : ℂ)) ^ P = Complex.exp (-((P : ℕ) : ℂ) * (t : ℂ)) := by
    rw [← Complex.exp_nat_mul]; congr 1; ring
  rw [h1, h2]

private lemma summable_norm_logGenFun_term (ℓ : ℕ) {t : ℝ} (ht : 0 < t) (θ : ℝ) :
    Summable fun δ : Fin ℓ → ℕ+ ↦
      ‖(∏ j : Fin ℓ, ((δ j : ℕ) : ℂ) ^ ((ℓ : ℤ) - 2 - (j : ℤ))) *
        Complex.exp (-(t : ℂ) + Complex.I * (θ : ℂ)) ^ (∏ j : Fin ℓ, (δ j : ℕ))‖ := by
  have hz : ‖Complex.exp (-(t : ℂ) + Complex.I * (θ : ℂ))‖ < 1 := by
    rw [Complex.norm_exp, show (-(t : ℂ) + Complex.I * (θ : ℂ)).re = -t by simp]
    exact Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)
  refine (summable_staircaseZ_term ℓ ((ℓ : ℤ) - 1) ht).congr fun δ ↦ ?_
  set P : ℕ := ∏ j : Fin ℓ, (δ j : ℕ)
  rw [norm_mul, norm_prod, norm_pow, Complex.norm_exp,
    show (-(t : ℂ) + Complex.I * (θ : ℂ)).re = -t by simp, ← Real.exp_nat_mul]
  have hprod : (∏ j : Fin ℓ, ‖((δ j : ℕ) : ℂ) ^ ((ℓ : ℤ) - 2 - (j : ℤ))‖) =
      ∏ j : Fin ℓ, ((δ j : ℕ) : ℝ) ^ (((ℓ : ℤ) - 1) - (j : ℤ) - 1) :=
    Finset.prod_congr rfl fun j _ ↦ by
      rw [norm_zpow, Complex.norm_natCast]; congr 1; ring
  have hexp : Real.exp ((P : ℝ) * -t) = Real.exp (-((P : ℕ) : ℝ) * t) := by
    congr 1; ring
  rw [hprod, hexp]

/-- Bryan--Fulman bivariate exponential generating function identity for `bivariateGenFun`:
$$\mathscr{G}_\ell(x, z) = \sum_{n=0}^\infty \left(\frac{1}{n!} \sum_{k=0}^n
  A(\ell, n, k) x^k\right) z^n$$
for all $\ell \ge 1$, $x \in \mathbb{C}$, and $|z| < 1$. -/
theorem bivariateGenFun_eq_tsum_commutingOrbitCount {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (x : ℂ) {z : ℂ}
    (hz : ‖z‖ < 1) :
    bivariateGenFun ℓ x z = ∑' n : ℕ,
      ((∑ k ∈ Finset.range (n + 1), (Equiv.Perm.commutingOrbitCount ℓ n k : ℂ) * x ^ k) /
        (n.factorial : ℂ)) * z ^ n := by
  have hsum := Equiv.Perm.hasSum_commutingOrbitCount_bivariate_egf hℓ x hz
  rw [bivariateGenFun_apply, logGenFun_def, ← hsum.tsum_eq]
  refine tsum_congr fun n ↦ ?_
  ring

/-- Power-series expansion `HasFPowerSeriesOnBall` of $z \mapsto \mathscr{G}_\ell(x, z)$ on
the unit disc $|z| < 1$ around $z = 0$. -/
theorem hasFPowerSeriesOnBall_bivariateGenFun {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (x : ℂ) :
    HasFPowerSeriesOnBall (bivariateGenFun ℓ x)
      (FormalMultilinearSeries.ofScalars ℂ fun n : ℕ ↦
        (∑ k ∈ Finset.range (n + 1), (Equiv.Perm.commutingOrbitCount ℓ n k : ℂ) * x ^ k) /
          (n.factorial : ℂ)) 0 1 := by
  let c : ℕ → ℂ := fun n ↦
    (∑ k ∈ Finset.range (n + 1), (Equiv.Perm.commutingOrbitCount ℓ n k : ℂ) * x ^ k) /
      (n.factorial : ℂ)
  have hrad : (1 : ℝ≥0∞) ≤ (FormalMultilinearSeries.ofScalars ℂ c).radius := by
    refine le_of_forall_lt fun r hr ↦ ?_
    have hr1 : r < (1 : ℝ≥0∞) := by simpa using hr
    obtain ⟨q, hq1, hq2⟩ := exists_between hr1
    set r₀ : ℝ≥0 := q.toNNReal
    have hq_top : q ≠ ⊤ := ne_top_of_lt hq2
    have hqr₀ : (r₀ : ℝ≥0∞) = q := ENNReal.coe_toNNReal hq_top
    have hr₀_lt_one : (r₀ : ℝ) < 1 := by
      have : (r₀ : ℝ≥0∞) < (1 : ℝ≥0∞) := hqr₀.symm ▸ hq2
      exact_mod_cast this
    have h_abs_summable : Summable fun n : ℕ ↦ ‖c n‖ * (r₀ : ℝ) ^ n := by
      let u : ℕ → ℝ := fun n ↦
        (∑ k ∈ Finset.range (n + 1),
          (Equiv.Perm.commutingOrbitCount ℓ n k : ℝ) * ‖x‖ ^ k) * (r₀ : ℝ) ^ n / (n.factorial : ℝ)
      have hu : Summable u := by
        have hsum_c := Equiv.Perm.hasSum_commutingOrbitCount_bivariate_egf hℓ (‖x‖ : ℂ)
          (z := (r₀ : ℂ)) (by simpa [Real.norm_of_nonneg r₀.coe_nonneg] using hr₀_lt_one)
        refine (Complex.summable_ofReal.mp ?_)
        refine hsum_c.summable.congr fun n ↦ ?_
        dsimp only [u]; push_cast; rfl
      refine Summable.of_nonneg_of_le
        (fun _ ↦ mul_nonneg (norm_nonneg _) (pow_nonneg r₀.coe_nonneg _))
        (fun n ↦ ?_) hu
      dsimp only [c, u]
      rw [norm_div, Complex.norm_natCast, div_mul_eq_mul_div]
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
      refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg r₀.coe_nonneg _)
      refine (norm_sum_le _ _).trans ?_
      refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [norm_mul, Complex.norm_natCast, norm_pow]
    have hs_fms : Summable fun n : ℕ ↦
        ‖FormalMultilinearSeries.ofScalars ℂ c n‖ * (r₀ : ℝ) ^ n := by
      simpa only [FormalMultilinearSeries.ofScalars_norm] using h_abs_summable
    exact lt_of_lt_of_le (hqr₀.symm ▸ hq1)
      ((FormalMultilinearSeries.ofScalars ℂ c).le_radius_of_summable_norm hs_fms)
  exact {
    r_le := hrad
    r_pos := zero_lt_one
    hasSum := fun {y} hy ↦ by
      have hy1 : ‖y‖ < 1 := by
        rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm, ENNReal.coe_lt_one_iff] at hy
        exact_mod_cast hy
      simp only [zero_add, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
      have hts := Equiv.Perm.hasSum_commutingOrbitCount_bivariate_egf hℓ x hy1
      rw [bivariateGenFun_apply, logGenFun_def]
      refine hts.congr_fun fun n ↦ by ring
  }

/-- Maximum modulus identity (`logMeq`) on $|z| = e^{-t}, |x| = \rho$:
$$\mathscr{M}_\ell(t, \rho) = \exp\bigl(n t - k \ln \rho + \rho Z_{\ell - 1}^{[\ell]}(t)\bigr)$$
for all $\ell \ge 1$, $n, k \in \mathbb{N}$, $t > 0$, and $\rho > 0$. -/
theorem contourMaxModulus_eq (ℓ n k : ℕ) {t ρ : ℝ} (ht : 0 < t) (hρ : 0 < ρ) :
    contourMaxModulus ℓ n k t ρ =
      Real.exp ((n : ℝ) * t - (k : ℝ) * Real.log ρ + ρ * staircaseZ ℓ ((ℓ : ℤ) - 1) t) := by
  let f : ℝ × ℝ → ℝ := fun p ↦
    let z : ℂ := Complex.exp (-(t : ℂ) + Complex.I * (p.1 : ℂ))
    let x : ℂ := (ρ : ℂ) * Complex.exp (Complex.I * (p.2 : ℂ))
    ‖z ^ (-(n : ℤ)) * x ^ (-(k : ℤ)) * bivariateGenFun ℓ x z‖
  let S : Set (ℝ × ℝ) := Set.Ioo (-Real.pi) Real.pi ×ˢ Set.Ioo (-Real.pi) Real.pi
  let M : ℝ := Real.exp ((n : ℝ) * t - (k : ℝ) * Real.log ρ + ρ * staircaseZ ℓ ((ℓ : ℤ) - 1) t)
  have hf_le : ∀ p : ℝ × ℝ, f p ≤ M := fun p ↦ by
    set θ : ℝ := p.1
    set ω : ℝ := p.2
    set z : ℂ := Complex.exp (-(t : ℂ) + Complex.I * (θ : ℂ))
    set x : ℂ := (ρ : ℂ) * Complex.exp (Complex.I * (ω : ℂ))
    have hz_norm : ‖z‖ = Real.exp (-t) := by
      rw [Complex.norm_exp, show (-(t : ℂ) + Complex.I * (θ : ℂ)).re = -t by simp]
    have hx_norm : ‖x‖ = ρ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.le, Complex.norm_exp,
        show (Complex.I * (ω : ℂ)).re = 0 by simp, Real.exp_zero, mul_one]
    have hzn : ‖z ^ (-(n : ℤ))‖ = Real.exp ((n : ℝ) * t) := by
      rw [norm_zpow, hz_norm, zpow_neg, zpow_natCast, ← Real.exp_nat_mul,
        show (n : ℝ) * -t = -((n : ℝ) * t) by ring, Real.exp_neg, inv_inv]
    have hxk : ‖x ^ (-(k : ℤ))‖ = Real.exp (-(k : ℝ) * Real.log ρ) := by
      rw [norm_zpow, hx_norm, zpow_neg, zpow_natCast, ← Real.rpow_natCast,
        ← Real.rpow_neg hρ.le, Real.rpow_def_of_pos hρ]
      congr 1; ring
    have hlog_le : ‖x * logGenFun ℓ z‖ ≤ ρ * staircaseZ ℓ ((ℓ : ℤ) - 1) t := by
      rw [norm_mul, hx_norm, logGenFun_def]
      refine mul_le_mul_of_nonneg_left ?_ hρ.le
      refine (norm_tsum_le_tsum_norm (summable_norm_logGenFun_term ℓ ht θ)).trans_eq ?_
      rw [staircaseZ_def]
      refine tsum_congr fun δ ↦ ?_
      set P : ℕ := ∏ j : Fin ℓ, (δ j : ℕ)
      rw [norm_mul, norm_prod, norm_pow, hz_norm, ← Real.exp_nat_mul]
      have hp : (∏ j : Fin ℓ, ‖((δ j : ℕ) : ℂ) ^ ((ℓ : ℤ) - 2 - (j : ℤ))‖) =
          ∏ j : Fin ℓ, ((δ j : ℕ) : ℝ) ^ (((ℓ : ℤ) - 1) - (j : ℤ) - 1) :=
        Finset.prod_congr rfl fun j _ ↦ by
          rw [norm_zpow, Complex.norm_natCast]; congr 1; ring
      have he : Real.exp ((P : ℝ) * -t) = Real.exp (-((P : ℕ) : ℝ) * t) := by
        congr 1; ring
      rw [hp, he]
    have hre_le : (x * logGenFun ℓ z).re ≤ ρ * staircaseZ ℓ ((ℓ : ℤ) - 1) t :=
      (Complex.re_le_norm _).trans hlog_le
    have hG_norm : ‖bivariateGenFun ℓ x z‖ ≤ Real.exp (ρ * staircaseZ ℓ ((ℓ : ℤ) - 1) t) := by
      rw [bivariateGenFun_apply, Complex.norm_exp]
      exact Real.exp_le_exp.mpr hre_le
    change ‖z ^ (-(n : ℤ)) * x ^ (-(k : ℤ)) * bivariateGenFun ℓ x z‖ ≤ M
    rw [norm_mul, norm_mul, hzn, hxk]
    calc Real.exp ((n : ℝ) * t) * Real.exp (-(k : ℝ) * Real.log ρ) * ‖bivariateGenFun ℓ x z‖
        ≤ Real.exp ((n : ℝ) * t) * Real.exp (-(k : ℝ) * Real.log ρ) *
            Real.exp (ρ * staircaseZ ℓ ((ℓ : ℤ) - 1) t) := by
          gcongr
      _ = M := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hf_zero : f (0, 0) = M := by
    dsimp only [f]
    simp only [Complex.ofReal_zero, mul_zero, add_zero, Complex.exp_zero, mul_one]
    have hz0 : (Complex.exp (-(t : ℂ))) ^ (-(n : ℤ)) =
        ((Real.exp ((n : ℝ) * t) : ℝ) : ℂ) := by
      rw [← Complex.exp_int_mul, Complex.ofReal_exp]; congr 1; push_cast; ring
    have hx0 : ((ρ : ℂ)) ^ (-(k : ℤ)) = ((Real.exp (-(k : ℝ) * Real.log ρ) : ℝ) : ℂ) := by
      rw [zpow_neg, zpow_natCast, ← Complex.ofReal_pow, ← Complex.ofReal_inv]
      congr 1
      rw [← Real.rpow_natCast, ← Real.rpow_neg hρ.le, Real.rpow_def_of_pos hρ]
      congr 1; ring
    have hG0 : bivariateGenFun ℓ (ρ : ℂ) (Complex.exp (-(t : ℂ))) =
        ((Real.exp (ρ * staircaseZ ℓ ((ℓ : ℤ) - 1) t) : ℝ) : ℂ) := by
      rw [bivariateGenFun_apply, logGenFun_exp_neg_eq ℓ ht, ← Complex.ofReal_mul,
        Complex.ofReal_exp]
    rw [hz0, hx0, hG0, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), ← Real.exp_add, ← Real.exp_add]
    congr 1; ring
  have hmem : (0, 0) ∈ S := ⟨Set.mem_Ioo.mpr ⟨neg_lt_zero.mpr Real.pi_pos, Real.pi_pos⟩,
    Set.mem_Ioo.mpr ⟨neg_lt_zero.mpr Real.pi_pos, Real.pi_pos⟩⟩
  rw [contourMaxModulus_def]
  change sSup (f '' S) = M
  exact IsGreatest.csSup_eq ⟨⟨(0, 0), hmem, hf_zero⟩, fun _ ⟨p, _, hp⟩ ↦ hp ▸ hf_le p⟩

/-- Algebraic identity relating `saddleIntegrand` to the normalized Cauchy integrand
$z^{-n} x^{-k} \mathscr{G}_\ell(x, z)$ on $|z| = e^{-t}, |x| = \rho$. -/
theorem saddleIntegrand_eq (ℓ n k : ℕ) {t ρ : ℝ} (ht : 0 < t) (hρ : 0 < ρ) (θ ω : ℝ) :
    let z : ℂ := Complex.exp (-(t : ℂ) + Complex.I * (θ : ℂ))
    let x : ℂ := (ρ : ℂ) * Complex.exp (Complex.I * (ω : ℂ))
    (contourMaxModulus ℓ n k t ρ : ℂ) * saddleIntegrand ℓ n k t ρ θ ω =
      z ^ (-(n : ℤ)) * x ^ (-(k : ℤ)) * bivariateGenFun ℓ x z := by
  intro z x
  rw [contourMaxModulus_eq ℓ n k ht hρ, saddleIntegrand_apply, saddleQ_apply]
  have hlog : logGenFun ℓ z =
      ∑' δ : Fin ℓ → ℕ+,
        (∏ j : Fin ℓ, ((δ j : ℕ) : ℂ) ^ ((ℓ : ℤ) - 2 - (j : ℤ))) *
          Complex.exp (-(((∏ j : Fin ℓ, (δ j : ℕ)) : ℕ) : ℂ) * (t : ℂ)) *
          Complex.exp (Complex.I * (((∏ j : Fin ℓ, (δ j : ℕ)) : ℕ) : ℂ) * (θ : ℂ)) := by
    rw [logGenFun_def]
    refine tsum_congr fun δ ↦ ?_
    set P : ℕ := ∏ j : Fin ℓ, (δ j : ℕ)
    have hpow : z ^ P = Complex.exp (-((P : ℕ) : ℂ) * (t : ℂ)) *
        Complex.exp (Complex.I * ((P : ℕ) : ℂ) * (θ : ℂ)) := by
      dsimp only [z]
      rw [← Complex.exp_nat_mul, ← Complex.exp_add]
      congr 1; ring
    rw [hpow, ← mul_assoc]
  have hx_mul_log : x * logGenFun ℓ z =
      (ρ : ℂ) * ∑' δ : Fin ℓ → ℕ+,
        (∏ j : Fin ℓ, ((δ j : ℕ) : ℂ) ^ ((ℓ : ℤ) - 2 - (j : ℤ))) *
          Complex.exp (-(((∏ j : Fin ℓ, (δ j : ℕ)) : ℕ) : ℂ) * (t : ℂ)) *
          Complex.exp (Complex.I *
            ((ω : ℂ) + (((∏ j : Fin ℓ, (δ j : ℕ)) : ℕ) : ℂ) * (θ : ℂ))) := by
    rw [hlog, show x = (ρ : ℂ) * Complex.exp (Complex.I * (ω : ℂ)) from rfl,
      mul_assoc, ← tsum_mul_left]
    congr 1
    refine tsum_congr fun δ ↦ ?_
    rw [show Complex.I * ((ω : ℂ) + (((∏ j : Fin ℓ, (δ j : ℕ)) : ℕ) : ℂ) * (θ : ℂ)) =
        Complex.I * (ω : ℂ) + Complex.I * (((∏ j : Fin ℓ, (δ j : ℕ)) : ℕ) : ℂ) * (θ : ℂ)
        by ring,
      Complex.exp_add]
    ring
  have hsum_pos : Summable fun δ : Fin ℓ → ℕ+ ↦
      (∏ j : Fin ℓ, ((δ j : ℕ) : ℂ) ^ ((ℓ : ℤ) - 2 - (j : ℤ))) *
        Complex.exp (-(((∏ j : Fin ℓ, (δ j : ℕ)) : ℕ) : ℂ) * (t : ℂ)) := by
    refine (summable_multiZ_term ℓ (fun j : Fin ℓ ↦ (((ℓ : ℤ) - 1 - (j : ℤ) : ℤ) : ℂ)) ht).congr
      fun δ ↦ ?_
    congr 1
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [show ((((ℓ : ℤ) - 1 - (j : ℤ) : ℤ) : ℂ) - 1) = (((ℓ : ℤ) - 2 - (j : ℤ) : ℤ) : ℂ)
      by push_cast; ring, Complex.cpow_intCast]
  have hsum_rot : Summable fun δ : Fin ℓ → ℕ+ ↦
      (∏ j : Fin ℓ, ((δ j : ℕ) : ℂ) ^ ((ℓ : ℤ) - 2 - (j : ℤ))) *
        Complex.exp (-(((∏ j : Fin ℓ, (δ j : ℕ)) : ℕ) : ℂ) * (t : ℂ)) *
        Complex.exp (Complex.I * ((ω : ℂ) + (((∏ j : Fin ℓ, (δ j : ℕ)) : ℕ) : ℂ) * (θ : ℂ))) := by
    refine Summable.of_norm ?_
    refine (summable_staircaseZ_term ℓ ((ℓ : ℤ) - 1) ht).congr fun δ ↦ ?_
    set P : ℕ := ∏ j : Fin ℓ, (δ j : ℕ)
    rw [norm_mul, norm_mul, norm_prod, Complex.norm_exp, Complex.norm_exp,
      show (-((P : ℕ) : ℂ) * (t : ℂ)).re = -((P : ℕ) : ℝ) * t by simp,
      show (Complex.I * ((ω : ℂ) + ((P : ℕ) : ℂ) * (θ : ℂ))).re = 0 by simp,
      Real.exp_zero, mul_one]
    congr 1
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [norm_zpow, Complex.norm_natCast]; congr 1; ring
  have htsum_diff :
      (∑' δ : Fin ℓ → ℕ+,
        (∏ j : Fin ℓ, ((δ j : ℕ) : ℂ) ^ ((ℓ : ℤ) - 2 - (j : ℤ))) *
          Complex.exp (-(((∏ j : Fin ℓ, (δ j : ℕ)) : ℕ) : ℂ) * (t : ℂ)) *
          (1 - Complex.exp (Complex.I *
            ((ω : ℂ) + (((∏ j : Fin ℓ, (δ j : ℕ)) : ℕ) : ℂ) * (θ : ℂ))))) =
      (staircaseZ ℓ ((ℓ : ℤ) - 1) t : ℂ) -
        ∑' δ : Fin ℓ → ℕ+,
          (∏ j : Fin ℓ, ((δ j : ℕ) : ℂ) ^ ((ℓ : ℤ) - 2 - (j : ℤ))) *
            Complex.exp (-(((∏ j : Fin ℓ, (δ j : ℕ)) : ℕ) : ℂ) * (t : ℂ)) *
            Complex.exp (Complex.I *
              ((ω : ℂ) + (((∏ j : Fin ℓ, (δ j : ℕ)) : ℕ) : ℂ) * (θ : ℂ))) := by
    rw [← logGenFun_exp_neg_eq ℓ ht, logGenFun_def]
    have h1 : (∑' δ : Fin ℓ → ℕ+,
        (∏ j : Fin ℓ, ((δ j : ℕ) : ℂ) ^ ((ℓ : ℤ) - 2 - (j : ℤ))) *
          Complex.exp (-(((∏ j : Fin ℓ, (δ j : ℕ)) : ℕ) : ℂ) * (t : ℂ))) =
        ∑' δ : Fin ℓ → ℕ+,
          (∏ j : Fin ℓ, ((δ j : ℕ) : ℂ) ^ ((ℓ : ℤ) - 2 - (j : ℤ))) *
            Complex.exp (-(t : ℂ)) ^ (∏ j : Fin ℓ, (δ j : ℕ)) :=
      tsum_congr fun δ ↦ by rw [← Complex.exp_nat_mul]; congr 2; ring
    rw [← h1, ← hsum_pos.tsum_sub hsum_rot]
    refine tsum_congr fun δ ↦ by ring
  have hzn :
      z ^ (-(n : ℤ)) = Complex.exp ((n : ℂ) * (t : ℂ) - Complex.I * (n : ℂ) * (θ : ℂ)) := by
    dsimp only [z]
    rw [← Complex.exp_int_mul]
    congr 1; push_cast; ring
  have hxk : x ^ (-(k : ℤ)) =
      Complex.exp (-(k : ℂ) * (Real.log ρ : ℂ) - Complex.I * (k : ℂ) * (ω : ℂ)) := by
    dsimp only [x]
    rw [mul_zpow, ← Complex.exp_int_mul, zpow_neg, zpow_natCast, ← Complex.ofReal_pow,
      ← Complex.ofReal_inv, ← Real.rpow_natCast, ← Real.rpow_neg hρ.le, Real.rpow_def_of_pos hρ,
      Complex.ofReal_exp, ← Complex.exp_add]
    congr 1; push_cast; ring
  rw [bivariateGenFun_apply, hx_mul_log, Complex.ofReal_exp, ← Complex.exp_add, hzn, hxk,
    ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  rw [htsum_diff]
  push_cast; ring

private lemma norm_saddleQ_term_le (ℓ : ℕ) (t θ ω : ℝ) (δ : Fin ℓ → ℕ+) :
    ‖(∏ j : Fin ℓ, ((δ j : ℕ) : ℂ) ^ ((ℓ : ℤ) - 2 - (j : ℤ))) *
      Complex.exp (-(((∏ j : Fin ℓ, (δ j : ℕ)) : ℕ) : ℂ) * (t : ℂ)) *
      (1 - Complex.exp (Complex.I *
        ((ω : ℂ) + (((∏ j : Fin ℓ, (δ j : ℕ)) : ℕ) : ℂ) * (θ : ℂ))))‖ ≤
      2 * ((∏ j : Fin ℓ, ((δ j : ℕ) : ℝ) ^ (((ℓ : ℤ) - 1) - (j : ℤ) - 1)) *
        Real.exp (-(((∏ j : Fin ℓ, (δ j : ℕ)) : ℕ) : ℝ) * t)) := by
  set P : ℕ := ∏ j : Fin ℓ, (δ j : ℕ)
  have hrot_le : ‖1 - Complex.exp (Complex.I * ((ω : ℂ) + ((P : ℕ) : ℂ) * (θ : ℂ)))‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one, Complex.norm_exp,
      show (Complex.I * ((ω : ℂ) + ((P : ℕ) : ℂ) * (θ : ℂ))).re = 0 by simp, Real.exp_zero]
    norm_num
  have hcoeff_eq :
      ‖(∏ j : Fin ℓ, ((δ j : ℕ) : ℂ) ^ ((ℓ : ℤ) - 2 - (j : ℤ))) *
        Complex.exp (-((P : ℕ) : ℂ) * (t : ℂ))‖ =
      (∏ j : Fin ℓ, ((δ j : ℕ) : ℝ) ^ (((ℓ : ℤ) - 1) - (j : ℤ) - 1)) *
        Real.exp (-((P : ℕ) : ℝ) * t) := by
    rw [norm_mul, norm_prod, Complex.norm_exp,
      show (-((P : ℕ) : ℂ) * (t : ℂ)).re = -((P : ℕ) : ℝ) * t by simp]
    congr 1
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [norm_zpow, Complex.norm_natCast]; congr 1; ring
  rw [norm_mul, hcoeff_eq]
  calc (∏ j : Fin ℓ, ((δ j : ℕ) : ℝ) ^ (((ℓ : ℤ) - 1) - (j : ℤ) - 1)) *
        Real.exp (-((P : ℕ) : ℝ) * t) *
        ‖1 - Complex.exp (Complex.I * ((ω : ℂ) + ((P : ℕ) : ℂ) * (θ : ℂ)))‖
      ≤ (∏ j : Fin ℓ, ((δ j : ℕ) : ℝ) ^ (((ℓ : ℤ) - 1) - (j : ℤ) - 1)) *
          Real.exp (-((P : ℕ) : ℝ) * t) * 2 :=
        mul_le_mul_of_nonneg_left hrot_le (staircaseZ_term_pos ℓ ((ℓ : ℤ) - 1) t δ).le
    _ = 2 * ((∏ j : Fin ℓ, ((δ j : ℕ) : ℝ) ^ (((ℓ : ℤ) - 1) - (j : ℤ) - 1)) *
          Real.exp (-((P : ℕ) : ℝ) * t)) := by ring

/-- Modulus bound `‖saddleIntegrand ℓ n k t ρ θ ω‖ ≤ 1` for $t > 0$ and $\rho \ge 0$. -/
theorem norm_saddleIntegrand_le (ℓ n k : ℕ) {t ρ : ℝ} (ht : 0 < t) (hρ : 0 ≤ ρ) (θ ω : ℝ) :
    ‖saddleIntegrand ℓ n k t ρ θ ω‖ ≤ 1 := by
  rw [saddleIntegrand_apply, Complex.norm_exp, Real.exp_le_one_iff]
  have hsum : Summable fun δ : Fin ℓ → ℕ+ ↦
      (∏ j : Fin ℓ, ((δ j : ℕ) : ℂ) ^ ((ℓ : ℤ) - 2 - (j : ℤ))) *
        Complex.exp (-(((∏ j : Fin ℓ, (δ j : ℕ)) : ℕ) : ℂ) * (t : ℂ)) *
        (1 - Complex.exp (Complex.I *
          ((ω : ℂ) + (((∏ j : Fin ℓ, (δ j : ℕ)) : ℕ) : ℂ) * (θ : ℂ)))) :=
    Summable.of_norm <|
      ((summable_staircaseZ_term ℓ ((ℓ : ℤ) - 1) ht).mul_left 2).of_nonneg_of_le
        (fun _ ↦ norm_nonneg _) (fun δ ↦ norm_saddleQ_term_le ℓ t θ ω δ)
  have hQ_re : (saddleQ ℓ n k t ρ θ ω).re =
      ρ * ∑' δ : Fin ℓ → ℕ+,
        (∏ j : Fin ℓ, ((δ j : ℕ) : ℝ) ^ (((ℓ : ℤ) - 1) - (j : ℤ) - 1)) *
          Real.exp (-(((∏ j : Fin ℓ, (δ j : ℕ)) : ℕ) : ℝ) * t) *
          (1 - Real.cos (ω + (((∏ j : Fin ℓ, (δ j : ℕ)) : ℕ) : ℝ) * θ)) := by
    rw [saddleQ_apply]
    simp only [add_re, mul_re, I_re, zero_mul, I_im, ofReal_re, ofReal_im, mul_zero,
      sub_self, natCast_re, natCast_im, zero_add, sub_zero]
    rw [← Complex.reCLM_apply, ContinuousLinearMap.map_tsum Complex.reCLM hsum]
    congr 1
    refine tsum_congr fun δ ↦ ?_
    set P : ℕ := ∏ j : Fin ℓ, (δ j : ℕ)
    have hreal_c :
        (∏ j : Fin ℓ, ((δ j : ℕ) : ℂ) ^ ((ℓ : ℤ) - 2 - (j : ℤ))) *
          Complex.exp (-((P : ℕ) : ℂ) * (t : ℂ)) =
        (((∏ j : Fin ℓ, ((δ j : ℕ) : ℝ) ^ (((ℓ : ℤ) - 1) - (j : ℤ) - 1)) *
          Real.exp (-((P : ℕ) : ℝ) * t) : ℝ) : ℂ) := by
      rw [Complex.ofReal_mul, Complex.ofReal_prod, Complex.ofReal_exp]
      congr 1
      · refine Finset.prod_congr rfl fun j _ ↦ ?_
        rw [Complex.ofReal_zpow, Complex.ofReal_natCast]; congr 1; ring
      · push_cast; ring_nf
    have h1sub : (1 - Complex.exp (Complex.I * ((ω : ℂ) + ((P : ℕ) : ℂ) * (θ : ℂ)))).re =
        1 - Real.cos (ω + ((P : ℕ) : ℝ) * θ) := by
      have harg : Complex.I * ((ω : ℂ) + ((P : ℕ) : ℂ) * (θ : ℂ)) =
          ((ω + ((P : ℕ) : ℝ) * θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [sub_re, one_re, harg, Complex.exp_ofReal_mul_I_re]
    rw [hreal_c, Complex.reCLM_apply, Complex.re_ofReal_mul, h1sub]
  have hQ_nn : 0 ≤ (saddleQ ℓ n k t ρ θ ω).re := by
    rw [hQ_re]
    refine mul_nonneg hρ (tsum_nonneg fun δ ↦ ?_)
    refine mul_nonneg (staircaseZ_term_pos ℓ ((ℓ : ℤ) - 1) t δ).le ?_
    linarith [Real.cos_le_one (ω + (((∏ j : Fin ℓ, (δ j : ℕ)) : ℕ) : ℝ) * θ)]
  rw [neg_re]
  linarith

private lemma intervalIntegral_neg_pi_to_pi_eq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : ℝ → E) (hf : Function.Periodic f (2 * Real.pi)) :
    (∫ θ in (-Real.pi)..Real.pi, f θ) = ∫ θ in (0 : ℝ)..(2 * Real.pi), f θ := by
  have h1 := hf.intervalIntegral_add_eq (-Real.pi) 0
  simpa [show -Real.pi + 2 * Real.pi = Real.pi by ring, zero_add] using h1

private lemma continuous_saddleIntegrand (ℓ n k : ℕ) {t ρ : ℝ} (ht : 0 < t) :
    Continuous fun p : ℝ × ℝ ↦ saddleIntegrand ℓ n k t ρ p.1 p.2 := by
  have hsum : Continuous fun p : ℝ × ℝ ↦ ∑' δ : Fin ℓ → ℕ+,
      (∏ j : Fin ℓ, ((δ j : ℕ) : ℂ) ^ ((ℓ : ℤ) - 2 - (j : ℤ))) *
        Complex.exp (-(((∏ j : Fin ℓ, (δ j : ℕ)) : ℕ) : ℂ) * (t : ℂ)) *
        (1 - Complex.exp (Complex.I *
          ((p.2 : ℂ) + (((∏ j : Fin ℓ, (δ j : ℕ)) : ℕ) : ℂ) * (p.1 : ℂ)))) :=
    continuousOn_univ.mp (continuousOn_tsum (u := fun δ : Fin ℓ → ℕ+ ↦ 2 *
        ((∏ j : Fin ℓ, ((δ j : ℕ) : ℝ) ^ (((ℓ : ℤ) - 1) - (j : ℤ) - 1)) *
          Real.exp (-(((∏ j : Fin ℓ, (δ j : ℕ)) : ℕ) : ℝ) * t)))
      (fun δ ↦ (Continuous.continuousOn (by fun_prop)))
      ((summable_staircaseZ_term ℓ ((ℓ : ℤ) - 1) ht).mul_left 2)
      fun δ p _ ↦ norm_saddleQ_term_le ℓ t p.1 p.2 δ)
  have hQ : Continuous fun p : ℝ × ℝ ↦ saddleQ ℓ n k t ρ p.1 p.2 := by
    simp_rw [saddleQ_apply]
    exact ((continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst)).add
      (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd))).add
      (continuous_const.mul hsum)
  exact Complex.continuous_exp.comp hQ.neg

private lemma periodic_saddleIntegrand_fst (ℓ n k : ℕ) (t ρ ω : ℝ) :
    Function.Periodic (fun θ ↦ saddleIntegrand ℓ n k t ρ θ ω) (2 * Real.pi) := fun θ ↦ by
  have heq : saddleQ ℓ n k t ρ (θ + 2 * Real.pi) ω =
      saddleQ ℓ n k t ρ θ ω + ((n : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    rw [saddleQ_apply, saddleQ_apply]
    have hsum : (∑' δ : Fin ℓ → ℕ+,
        (∏ j : Fin ℓ, ((δ j : ℕ) : ℂ) ^ ((ℓ : ℤ) - 2 - (j : ℤ))) *
          Complex.exp (-(((∏ j : Fin ℓ, (δ j : ℕ)) : ℕ) : ℂ) * (t : ℂ)) *
          (1 - Complex.exp (Complex.I *
            ((ω : ℂ) + (((∏ j : Fin ℓ, (δ j : ℕ)) : ℕ) : ℂ) *
              ((θ + 2 * Real.pi : ℝ) : ℂ))))) =
        ∑' δ : Fin ℓ → ℕ+,
          (∏ j : Fin ℓ, ((δ j : ℕ) : ℂ) ^ ((ℓ : ℤ) - 2 - (j : ℤ))) *
            Complex.exp (-(((∏ j : Fin ℓ, (δ j : ℕ)) : ℕ) : ℂ) * (t : ℂ)) *
            (1 - Complex.exp (Complex.I *
              ((ω : ℂ) + (((∏ j : Fin ℓ, (δ j : ℕ)) : ℕ) : ℂ) * (θ : ℂ)))) := by
      refine tsum_congr fun δ ↦ ?_
      set P : ℕ := ∏ j : Fin ℓ, (δ j : ℕ)
      have hexp_per : Complex.exp (Complex.I *
            ((ω : ℂ) + ((P : ℕ) : ℂ) * ((θ + 2 * Real.pi : ℝ) : ℂ))) =
          Complex.exp (Complex.I * ((ω : ℂ) + ((P : ℕ) : ℂ) * (θ : ℂ)) +
            ((P : ℤ) : ℂ) * (2 * Real.pi * Complex.I)) := by
        congr 1; push_cast; ring
      rw [hexp_per, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [hsum]; push_cast; ring
  dsimp only
  rw [saddleIntegrand_apply, saddleIntegrand_apply, heq, neg_add, Complex.exp_add,
    ← neg_mul, ← Int.cast_neg, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma periodic_saddleIntegrand_snd (ℓ n k : ℕ) (t ρ θ : ℝ) :
    Function.Periodic (fun ω ↦ saddleIntegrand ℓ n k t ρ θ ω) (2 * Real.pi) := fun ω ↦ by
  have heq : saddleQ ℓ n k t ρ θ (ω + 2 * Real.pi) =
      saddleQ ℓ n k t ρ θ ω + ((k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    rw [saddleQ_apply, saddleQ_apply]
    have hsum : (∑' δ : Fin ℓ → ℕ+,
        (∏ j : Fin ℓ, ((δ j : ℕ) : ℂ) ^ ((ℓ : ℤ) - 2 - (j : ℤ))) *
          Complex.exp (-(((∏ j : Fin ℓ, (δ j : ℕ)) : ℕ) : ℂ) * (t : ℂ)) *
          (1 - Complex.exp (Complex.I *
            (((ω + 2 * Real.pi : ℝ) : ℂ) +
              (((∏ j : Fin ℓ, (δ j : ℕ)) : ℕ) : ℂ) * (θ : ℂ))))) =
        ∑' δ : Fin ℓ → ℕ+,
          (∏ j : Fin ℓ, ((δ j : ℕ) : ℂ) ^ ((ℓ : ℤ) - 2 - (j : ℤ))) *
            Complex.exp (-(((∏ j : Fin ℓ, (δ j : ℕ)) : ℕ) : ℂ) * (t : ℂ)) *
            (1 - Complex.exp (Complex.I *
              ((ω : ℂ) + (((∏ j : Fin ℓ, (δ j : ℕ)) : ℕ) : ℂ) * (θ : ℂ)))) := by
      refine tsum_congr fun δ ↦ ?_
      set P : ℕ := ∏ j : Fin ℓ, (δ j : ℕ)
      have hexp_per : Complex.exp (Complex.I *
            (((ω + 2 * Real.pi : ℝ) : ℂ) + ((P : ℕ) : ℂ) * (θ : ℂ))) =
          Complex.exp (Complex.I * ((ω : ℂ) + ((P : ℕ) : ℂ) * (θ : ℂ)) +
            ((1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I)) := by
        congr 1; push_cast; ring
      rw [hexp_per, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [hsum]; push_cast; ring
  dsimp only
  rw [saddleIntegrand_apply, saddleIntegrand_apply, heq, neg_add, Complex.exp_add,
    ← neg_mul, ← Int.cast_neg, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Double Cauchy contour integral representation (`multdeceq`):
$$\frac{A(\ell, n, k)}{n!} = \mathscr{M}_\ell(t, \rho)\,\mathscr{I}_{n,k}^{[\ell]}(t, \rho)$$
for all $\ell \ge 1$, $k \le n$, $t > 0$, and $\rho > 0$. -/
theorem commutingOrbitCount_div_factorial_eq_mul_saddleIntegral {ℓ n k : ℕ} (hℓ : 1 ≤ ℓ)
    (hkn : k ≤ n) {t ρ : ℝ} (ht : 0 < t) (hρ : 0 < ρ) :
    ((Equiv.Perm.commutingOrbitCount ℓ n k : ℂ) / (n.factorial : ℂ)) =
      (contourMaxModulus ℓ n k t ρ : ℂ) * saddleIntegral ℓ n k t ρ := by
  set Rz : ℝ := Real.exp (-t)
  have hRz_pos : 0 < Rz := Real.exp_pos (-t)
  have hRz_lt_one : Rz < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)
  have h2pi_ne : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have h2piI_ne : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero h2pi_ne Complex.I_ne_zero
  -- Step 1: Cauchy's formula on |z| = Rz
  have hcauchy_z : ∀ x : ℂ,
      (2 * (Real.pi : ℂ))⁻¹ *
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          circleMap 0 Rz θ ^ (-(n : ℤ)) * bivariateGenFun ℓ x (circleMap 0 Rz θ) =
      (∑ j ∈ Finset.range (n + 1),
        (Equiv.Perm.commutingOrbitCount ℓ n j : ℂ) * x ^ j) / (n.factorial : ℂ) := by
    intro x
    let c : ℕ → ℂ := fun m ↦
      (∑ j ∈ Finset.range (m + 1),
        (Equiv.Perm.commutingOrbitCount ℓ m j : ℂ) * x ^ j) / (m.factorial : ℂ)
    have hp := hasFPowerSeriesOnBall_bivariateGenFun hℓ x
    set RzNN : ℝ≥0 := ⟨Rz, hRz_pos.le⟩
    have hRzNN_lt : (RzNN : ℝ≥0∞) < 1 := by exact_mod_cast hRz_lt_one
    have hball_sub : Metric.closedBall (0 : ℂ) Rz ⊆ Metric.eball (0 : ℂ) 1 := by
      intro z hz
      rw [Metric.mem_closedBall, dist_zero_right] at hz
      rw [Metric.mem_eball, edist_zero_right]
      exact lt_of_le_of_lt
        (by simpa [eNorm_eq_nnNorm] using
          ENNReal.coe_le_coe.mpr (by exact_mod_cast hz : ‖z‖₊ ≤ RzNN))
        hRzNN_lt
    have hdiff_cl : DifferentiableOn ℂ (bivariateGenFun ℓ x) (Metric.closedBall 0 Rz) :=
      hp.differentiableOn.mono hball_sub
    have hcircle := hdiff_cl.circleIntegral_one_div_sub_center_pow_smul hRz_pos n
    have hit_deriv : iteratedDeriv n (bivariateGenFun ℓ x) 0 =
        (n.factorial : ℂ) * c n := by
      have h0 : ‖(0 : ℂ)‖ₑ < 1 := by simp
      have hts := hp.iteratedDeriv_eq_tsum_descFactorial_mul_pow (y := (0 : ℂ)) h0 n
      rw [hts, tsum_eq_single n fun m hm ↦ ?_]
      · simp only [Nat.descFactorial_self, Nat.sub_self, pow_zero, mul_one]; rfl
      · rcases hm.lt_or_gt with hm | hm
        · rw [Nat.descFactorial_eq_zero_iff_lt.mpr hm, Nat.cast_zero, zero_mul, zero_mul]
        · rw [zero_pow (Nat.sub_ne_zero_of_lt hm), mul_zero]
    have hcircle_re :
        (∮ z in C(0, Rz), (1 / (z - 0) ^ (n + 1)) • bivariateGenFun ℓ x z) =
        Complex.I * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          circleMap 0 Rz θ ^ (-(n : ℤ)) * bivariateGenFun ℓ x (circleMap 0 Rz θ) := by
      have htau := TauCeti.circleIntegral_sub_zpow_sub_one_smul (bivariateGenFun ℓ x) 0
        hRz_pos.ne' (-(n : ℤ))
      have hcongr : (∮ z in C(0, Rz), (1 / (z - 0) ^ (n + 1)) • bivariateGenFun ℓ x z) =
          ∮ z in C(0, Rz), (z - 0) ^ (-(n : ℤ) - 1) • bivariateGenFun ℓ x z := by
        refine circleIntegral.integral_congr hRz_pos.le fun z hz ↦ ?_
        have hz0 : z ≠ 0 := by
          rw [mem_sphere_zero_iff_norm] at hz
          exact norm_ne_zero_iff.mp (hz.symm ▸ hRz_pos.ne')
        rw [sub_zero, show (-(n : ℤ) - 1) = -((n + 1 : ℕ) : ℤ) by omega, zpow_neg,
          zpow_natCast, one_div, smul_eq_mul]
      rw [hcongr, htau]
      simp only [smul_eq_mul]
    rw [hcircle_re, hit_deriv, smul_eq_mul] at hcircle
    have hfac_ne : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hcancel : Complex.I * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          circleMap 0 Rz θ ^ (-(n : ℤ)) * bivariateGenFun ℓ x (circleMap 0 Rz θ) =
        2 * (Real.pi : ℂ) * Complex.I * c n := by
      rw [hcircle]
      field_simp [hfac_ne]
    apply mul_left_cancel₀ h2piI_ne
    calc (2 * (Real.pi : ℂ) * Complex.I) *
          ((2 * (Real.pi : ℂ))⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
            circleMap 0 Rz θ ^ (-(n : ℤ)) * bivariateGenFun ℓ x (circleMap 0 Rz θ))
        = Complex.I * ∫ θ in (0 : ℝ)..(2 * Real.pi),
            circleMap 0 Rz θ ^ (-(n : ℤ)) * bivariateGenFun ℓ x (circleMap 0 Rz θ) := by
          field_simp [h2pi_ne]
      _ = (2 * (Real.pi : ℂ) * Complex.I) * c n := hcancel
  -- Step 2: Integrate over |x| = ρ to extract [x^k] P_n(x) / n!
  have hcauchy_x :
      (2 * (Real.pi : ℂ))⁻¹ *
        ∫ ω in (0 : ℝ)..(2 * Real.pi),
          circleMap 0 ρ ω ^ (-(k : ℤ)) *
            ((∑ j ∈ Finset.range (n + 1),
              (Equiv.Perm.commutingOrbitCount ℓ n j : ℂ) *
                circleMap 0 ρ ω ^ j) / (n.factorial : ℂ)) =
      (Equiv.Perm.commutingOrbitCount ℓ n k : ℂ) / (n.factorial : ℂ) := by
    let P : ℂ → ℂ := fun x ↦
      (∑ j ∈ Finset.range (n + 1), (Equiv.Perm.commutingOrbitCount ℓ n j : ℂ) * x ^ j) /
        (n.factorial : ℂ)
    have hcircle_sum : (∮ x in C(0, ρ), (x - 0) ^ (-(k : ℤ) - 1) * P x) =
        2 * (Real.pi : ℂ) * Complex.I *
          ((Equiv.Perm.commutingOrbitCount ℓ n k : ℂ) / (n.factorial : ℂ)) := by
      have hexpand : Set.EqOn (fun x : ℂ ↦ (x - 0) ^ (-(k : ℤ) - 1) * P x)
          (fun x : ℂ ↦ ∑ j ∈ Finset.range (n + 1),
            ((Equiv.Perm.commutingOrbitCount ℓ n j : ℂ) / (n.factorial : ℂ)) *
              (x - 0) ^ ((j : ℤ) - (k : ℤ) - 1))
          (Metric.sphere (0 : ℂ) ρ) := by
        intro x hx
        have hx0 : x ≠ 0 := by
          rw [mem_sphere_zero_iff_norm] at hx
          exact norm_ne_zero_iff.mp (hx.symm ▸ hρ.ne')
        dsimp only [P]
        rw [Finset.sum_div, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [sub_zero, ← zpow_natCast x j]
        calc x ^ (-(k : ℤ) - 1) * ((Equiv.Perm.commutingOrbitCount ℓ n j : ℂ) * x ^ (j : ℤ) /
              (n.factorial : ℂ))
            = ((Equiv.Perm.commutingOrbitCount ℓ n j : ℂ) / (n.factorial : ℂ)) *
                (x ^ (-(k : ℤ) - 1) * x ^ (j : ℤ)) := by ring
          _ = ((Equiv.Perm.commutingOrbitCount ℓ n j : ℂ) / (n.factorial : ℂ)) *
                x ^ ((j : ℤ) - (k : ℤ) - 1) := by
              rw [← zpow_add₀ hx0]; congr 2; ring
      rw [circleIntegral.integral_congr hρ.le hexpand]
      have hci : ∀ j ∈ Finset.range (n + 1),
          CircleIntegrable (fun x : ℂ ↦
            ((Equiv.Perm.commutingOrbitCount ℓ n j : ℂ) / (n.factorial : ℂ)) *
              (x - 0) ^ ((j : ℤ) - (k : ℤ) - 1)) 0 ρ := fun j _ ↦ by
        have hbase : CircleIntegrable (fun x : ℂ ↦ (x - 0) ^ ((j : ℤ) - (k : ℤ) - 1)) 0 ρ := by
          rw [circleIntegrable_sub_zpow_iff]
          right; right
          simp [abs_of_pos hρ, hρ.ne]
        simpa only [Pi.smul_def, smul_eq_mul] using
          hbase.const_smul (a := ((Equiv.Perm.commutingOrbitCount ℓ n j : ℂ) / (n.factorial : ℂ)))
      rw [circleIntegral.integral_fun_sum hci]
      have hterm : ∀ j ∈ Finset.range (n + 1),
          (∮ x in C(0, ρ),
            ((Equiv.Perm.commutingOrbitCount ℓ n j : ℂ) / (n.factorial : ℂ)) *
              (x - 0) ^ ((j : ℤ) - (k : ℤ) - 1)) =
            if j = k then
              2 * (Real.pi : ℂ) * Complex.I *
                ((Equiv.Perm.commutingOrbitCount ℓ n k : ℂ) / (n.factorial : ℂ))
            else 0 := fun j _ ↦ by
        rw [circleIntegral.integral_const_mul]
        by_cases hjk : j = k
        · subst hjk
          simp only [↓reduceIte, sub_self, zero_sub, zpow_neg_one,
            circleIntegral.integral_sub_center_inv 0 hρ.ne']
          ring
        · have hne : (j : ℤ) - (k : ℤ) - 1 ≠ -1 := by omega
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hjk),
            circleIntegral.integral_sub_zpow_of_ne hne 0 0 ρ, mul_zero]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq',
        ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hkn)) h]
    have htau := TauCeti.circleIntegral_sub_zpow_sub_one_smul P 0 hρ.ne' (-(k : ℤ))
    simp only [smul_eq_mul] at htau
    rw [htau] at hcircle_sum
    apply mul_left_cancel₀ h2piI_ne
    calc (2 * (Real.pi : ℂ) * Complex.I) *
          ((2 * (Real.pi : ℂ))⁻¹ * ∫ ω in (0 : ℝ)..(2 * Real.pi),
            circleMap 0 ρ ω ^ (-(k : ℤ)) * P (circleMap 0 ρ ω))
        = Complex.I * ∫ ω in (0 : ℝ)..(2 * Real.pi),
            circleMap 0 ρ ω ^ (-(k : ℤ)) * P (circleMap 0 ρ ω) := by field_simp [h2pi_ne]
      _ = (2 * (Real.pi : ℂ) * Complex.I) *
            ((Equiv.Perm.commutingOrbitCount ℓ n k : ℂ) / (n.factorial : ℂ)) := hcircle_sum
  -- Step 3: Swap integrals, shift (-π, π) to (0, 2π), and factor M
  have hc_int : Continuous fun p : ℝ × ℝ ↦ saddleIntegrand ℓ n k t ρ p.1 p.2 :=
    continuous_saddleIntegrand ℓ n k ht
  have hswap_int :
      (∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ ω in (0 : ℝ)..(2 * Real.pi),
        saddleIntegrand ℓ n k t ρ θ ω) =
      ∫ ω in (0 : ℝ)..(2 * Real.pi), ∫ θ in (0 : ℝ)..(2 * Real.pi),
        saddleIntegrand ℓ n k t ρ θ ω := by
    refine MeasureTheory.intervalIntegral_intervalIntegral_swap
      (a := (0 : ℝ)) (b := 2 * Real.pi) (c := (0 : ℝ)) (d := 2 * Real.pi)
      (F := fun θ ω ↦ saddleIntegrand ℓ n k t ρ θ ω) ?_
    rw [Set.uIoc_of_le Real.two_pi_pos.le]
    exact (hc_int.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  have hper_shift :
      (∫ θ in (-Real.pi)..Real.pi, ∫ ω in (-Real.pi)..Real.pi,
        saddleIntegrand ℓ n k t ρ θ ω) =
      ∫ ω in (0 : ℝ)..(2 * Real.pi), ∫ θ in (0 : ℝ)..(2 * Real.pi),
        saddleIntegrand ℓ n k t ρ θ ω := by
    have hinner : ∀ θ : ℝ,
        (∫ ω in (-Real.pi)..Real.pi, saddleIntegrand ℓ n k t ρ θ ω) =
        ∫ ω in (0 : ℝ)..(2 * Real.pi), saddleIntegrand ℓ n k t ρ θ ω := fun θ ↦
      intervalIntegral_neg_pi_to_pi_eq _ (periodic_saddleIntegrand_snd ℓ n k t ρ θ)
    simp_rw [hinner]
    have houter_per : Function.Periodic
        (fun θ : ℝ ↦ ∫ ω in (0 : ℝ)..(2 * Real.pi), saddleIntegrand ℓ n k t ρ θ ω)
        (2 * Real.pi) := fun θ ↦ by
      refine intervalIntegral.integral_congr fun ω _ ↦ ?_
      exact periodic_saddleIntegrand_fst ℓ n k t ρ ω θ
    rw [intervalIntegral_neg_pi_to_pi_eq _ houter_per, hswap_int]
  have hpt_eq : ∀ θ ω : ℝ,
      (contourMaxModulus ℓ n k t ρ : ℂ) * saddleIntegrand ℓ n k t ρ θ ω =
        circleMap 0 Rz θ ^ (-(n : ℤ)) * circleMap 0 ρ ω ^ (-(k : ℤ)) *
          bivariateGenFun ℓ (circleMap 0 ρ ω) (circleMap 0 Rz θ) := fun θ ω ↦ by
    have hz_cm : circleMap 0 Rz θ = Complex.exp (-(t : ℂ) + Complex.I * (θ : ℂ)) := by
      rw [circleMap_zero, Complex.ofReal_exp, ← Complex.exp_add]
      congr 1; push_cast; ring
    have hx_cm : circleMap 0 ρ ω = (ρ : ℂ) * Complex.exp (Complex.I * (ω : ℂ)) := by
      rw [circleMap_zero]
      congr 2; ring
    rw [hz_cm, hx_cm]
    exact saddleIntegrand_eq ℓ n k ht hρ θ ω
  have hM_mul_int :
      (contourMaxModulus ℓ n k t ρ : ℂ) * saddleIntegral ℓ n k t ρ =
      (2 * (Real.pi : ℂ))⁻¹ * ∫ ω in (0 : ℝ)..(2 * Real.pi),
        circleMap 0 ρ ω ^ (-(k : ℤ)) *
          ((2 * (Real.pi : ℂ))⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
            circleMap 0 Rz θ ^ (-(n : ℤ)) *
              bivariateGenFun ℓ (circleMap 0 ρ ω) (circleMap 0 Rz θ)) := by
    rw [saddleIntegral_apply, hper_shift]
    calc (contourMaxModulus ℓ n k t ρ : ℂ) *
          (((2 * (Real.pi : ℂ))⁻¹ * (2 * (Real.pi : ℂ))⁻¹) *
            ∫ ω in (0 : ℝ)..(2 * Real.pi), ∫ θ in (0 : ℝ)..(2 * Real.pi),
              saddleIntegrand ℓ n k t ρ θ ω)
        = (2 * (Real.pi : ℂ))⁻¹ *
            ((2 * (Real.pi : ℂ))⁻¹ *
              ∫ ω in (0 : ℝ)..(2 * Real.pi), (contourMaxModulus ℓ n k t ρ : ℂ) *
                ∫ θ in (0 : ℝ)..(2 * Real.pi), saddleIntegrand ℓ n k t ρ θ ω) := by
          rw [mul_left_comm (contourMaxModulus ℓ n k t ρ : ℂ),
            ← intervalIntegral.integral_const_mul]; ring
      _ = (2 * (Real.pi : ℂ))⁻¹ *
            ((2 * (Real.pi : ℂ))⁻¹ *
              ∫ ω in (0 : ℝ)..(2 * Real.pi), ∫ θ in (0 : ℝ)..(2 * Real.pi),
                (contourMaxModulus ℓ n k t ρ : ℂ) * saddleIntegrand ℓ n k t ρ θ ω) := by
          congr 2; refine intervalIntegral.integral_congr fun ω _ ↦ ?_
          rw [intervalIntegral.integral_const_mul]
      _ = (2 * (Real.pi : ℂ))⁻¹ *
            ∫ ω in (0 : ℝ)..(2 * Real.pi), (2 * (Real.pi : ℂ))⁻¹ *
              ∫ θ in (0 : ℝ)..(2 * Real.pi),
                circleMap 0 Rz θ ^ (-(n : ℤ)) * circleMap 0 ρ ω ^ (-(k : ℤ)) *
                  bivariateGenFun ℓ (circleMap 0 ρ ω) (circleMap 0 Rz θ) := by
          rw [← intervalIntegral.integral_const_mul]
          congr 1; refine intervalIntegral.integral_congr fun ω _ ↦ ?_
          congr 1; refine intervalIntegral.integral_congr fun θ _ ↦ hpt_eq θ ω
      _ = (2 * (Real.pi : ℂ))⁻¹ * ∫ ω in (0 : ℝ)..(2 * Real.pi),
            circleMap 0 ρ ω ^ (-(k : ℤ)) *
              ((2 * (Real.pi : ℂ))⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
                circleMap 0 Rz θ ^ (-(n : ℤ)) *
                  bivariateGenFun ℓ (circleMap 0 ρ ω) (circleMap 0 Rz θ)) := by
          congr 1; refine intervalIntegral.integral_congr fun ω _ ↦ ?_
          have hpull : (∫ θ in (0 : ℝ)..(2 * Real.pi),
              circleMap 0 Rz θ ^ (-(n : ℤ)) * circleMap 0 ρ ω ^ (-(k : ℤ)) *
                bivariateGenFun ℓ (circleMap 0 ρ ω) (circleMap 0 Rz θ)) =
              circleMap 0 ρ ω ^ (-(k : ℤ)) *
                ∫ θ in (0 : ℝ)..(2 * Real.pi),
                  circleMap 0 Rz θ ^ (-(n : ℤ)) *
                    bivariateGenFun ℓ (circleMap 0 ρ ω) (circleMap 0 Rz θ) := by
            rw [← intervalIntegral.integral_const_mul]
            refine intervalIntegral.integral_congr fun θ _ ↦ by ring
          rw [hpull]; ring
  rw [hM_mul_int]
  simp_rw [hcauchy_z]
  exact hcauchy_x.symm

/-- Reality of the normalized saddle-point integral: `(saddleIntegral ℓ n k t ρ).im = 0`. -/
theorem im_saddleIntegral_eq_zero {ℓ n k : ℕ} (hℓ : 1 ≤ ℓ) (hkn : k ≤ n) {t ρ : ℝ} (ht : 0 < t)
    (hρ : 0 < ρ) :
    (saddleIntegral ℓ n k t ρ).im = 0 := by
  have heq := commutingOrbitCount_div_factorial_eq_mul_saddleIntegral hℓ hkn ht hρ
  have hM_pos : (contourMaxModulus ℓ n k t ρ : ℝ) ≠ 0 := by
    rw [contourMaxModulus_eq ℓ n k ht hρ]
    exact (Real.exp_pos _).ne'
  have hdiv : saddleIntegral ℓ n k t ρ =
      (((Equiv.Perm.commutingOrbitCount ℓ n k : ℝ) / (n.factorial : ℝ) /
        contourMaxModulus ℓ n k t ρ : ℝ) : ℂ) := by
    have hM_c : (contourMaxModulus ℓ n k t ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hM_pos
    apply mul_left_cancel₀ hM_c
    rw [← heq]
    push_cast
    field_simp [hM_pos]
  rw [hdiv, Complex.ofReal_im]

end Papers.arxiv_2506_06894

