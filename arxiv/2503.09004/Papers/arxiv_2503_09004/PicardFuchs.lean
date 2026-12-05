module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jihua Yang, Qipeng Zhang, "Bifurcation of
   limit cycles from a cubic reversible isochrone", arXiv:2503.09004,
   https://arxiv.org/abs/2503.09004. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Legendre

import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Asymptotic
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Hypergeometric
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.ModulusDerivative
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Monotonicity

/-!
# Picard–Fuchs Equations, Analyticity, Linear Independence, and Derivative Iteration

This module develops the analytic and differential-algebraic machinery for the complete elliptic
integrals evaluated at the complementary moduli `√(1 - s²)` and `√(1 - z⁴)` on `(0, 1)`, as used
in Section 3 of Jihua Yang and Qipeng Zhang (`arXiv:2503.09004`):

1. **Positivity and real-analyticity** of `KStar`, `EStar`, `KOfZ`, `EOfZ` on `(0, 1)`.
2. **Picard–Fuchs first-order ODEs** in `s` (`Ioo 0 1`) and in `z` (`z ≠ 0`, `z ^ 2 < 1` for
   `KOfZ`, and all `z ^ 2 < 1` including `z = 0` for `EOfZ`).
3. **Linear independence over `ℝ[s]` and `ℝ[z]`** (`linearIndependent_KStar_EStar_poly`,
   `linearIndependent_KOfZ_EOfZ_poly`) on `(0, 1)`, proved from the logarithmic singularity of
   `K(k)` and limit `E(k) → 1` as `k → 1⁻`.
4. **Higher-order derivative iteration** on `(-1, 1) \ {0}` for the `z`-variable
   (`lemma_3_1_general`, `lemma_3_1_balanced`) and on `(0, 1)` for the `s`-variable half-power
   form (`iteratedDeriv_halfPow_elliptic`, `iteratedDeriv_halfPow_elliptic_general`).

## Main declarations

* `KStar`, `EStar`, `KOfZ`, `EOfZ`
* `KStar_pos`, `EStar_pos`, `analyticOnNhd_KStar`, `analyticOnNhd_EStar`, `analyticOnNhd_KOfZ`,
  `analyticOnNhd_EOfZ`
* `hasDerivAt_KStar`, `hasDerivAt_EStar`, `hasDerivAt_KOfZ`, `hasDerivAt_EOfZ`
* `tendsto_KStar_nhdsGT_zero`, `tendsto_KOfZ_nhdsGT_zero`, `linearIndependent_KStar_EStar_poly`,
  `linearIndependent_KOfZ_EOfZ_poly`
* `iteratedDeriv_eqOn_succ_of_hasDerivAt`, `lemma_3_1_general`, `lemma_3_1_balanced`,
  `iteratedDeriv_halfPow_elliptic`, `iteratedDeriv_halfPow_elliptic_general`

## Source correspondence

* `main.tex`: Section 3.1, Equation `(3.3)`, Lemma 3.1.

## Formalization Notes

* `main.tex`, Lemma 3.1 (`L350–353`): the paper writes
  `z ∈ (-1, 1)` for `Ψ(z)` and its `l`-th derivative, overlooking the logarithmic singularity of
  `K(√(1 - z⁴))` at `z = 0`, writes `u^l (1 - u^4)^l` in the denominator instead of
  `z^l (1 - z^4)^l`, and states exact degrees `m + 4l` and `n + 4l` without a degree-balance
  hypothesis (`n ≤ m ≤ n + 4` or `max m n + 4l`). On `(-1, 1) \ {0}`, the corrected formula
  holds with degree bounds `≤ m + 4l` and `≤ n + 4l` under `n ≤ m ≤ n + 4`
  (`lemma_3_1_balanced`), and with `≤ max m n + 4l` in general (`lemma_3_1_general`).
-/

public section

noncomputable section

open Filter MeasureTheory Polynomial Real Set
open scoped Topology

namespace Papers.arxiv_2503_09004

/-! ### 1. Definitions, Positivity, and Real-Analyticity on `(0, 1)` -/

section BasicAnalytic

/-- Complete elliptic integral of the first kind at complementary modulus `√(1 - s²)`. -/
def KStar (s : ℝ) : ℝ := TauCeti.Real.legendreK (Real.sqrt (1 - s ^ 2))

lemma KStar_def (s : ℝ) : KStar s = TauCeti.Real.legendreK (Real.sqrt (1 - s ^ 2)) := by
  rw [KStar]

/-- Complete elliptic integral of the second kind at complementary modulus `√(1 - s²)`. -/
def EStar (s : ℝ) : ℝ := TauCeti.Real.legendreEc (Real.sqrt (1 - s ^ 2))

lemma EStar_def (s : ℝ) : EStar s = TauCeti.Real.legendreEc (Real.sqrt (1 - s ^ 2)) := by
  rw [EStar]

/-- Complete elliptic integral of the first kind at modulus `√(1 - z⁴)`. -/
def KOfZ (z : ℝ) : ℝ := TauCeti.Real.legendreK (Real.sqrt (1 - z ^ 4))

lemma KOfZ_def (z : ℝ) : KOfZ z = TauCeti.Real.legendreK (Real.sqrt (1 - z ^ 4)) := by rw [KOfZ]

/-- Complete elliptic integral of the second kind at modulus `√(1 - z⁴)`. -/
def EOfZ (z : ℝ) : ℝ := TauCeti.Real.legendreEc (Real.sqrt (1 - z ^ 4))

lemma EOfZ_def (z : ℝ) : EOfZ z = TauCeti.Real.legendreEc (Real.sqrt (1 - z ^ 4)) := by rw [EOfZ]

lemma KOfZ_eq_KStar (z : ℝ) : KOfZ z = KStar (z ^ 2) := by
  rw [KOfZ_def, KStar_def]; congr 2; ring

lemma EOfZ_eq_EStar (z : ℝ) : EOfZ z = EStar (z ^ 2) := by
  rw [EOfZ_def, EStar_def]; congr 2; ring

/-- Positivity of `KStar` when `s ≠ 0` and `s ^ 2 < 1`. -/
lemma KStar_pos_of_sq_lt_one {s : ℝ} (hs0 : s ≠ 0) (hs1 : s ^ 2 < 1) : 0 < KStar s := by
  rw [KStar_def]
  refine TauCeti.Real.legendreK_pos ?_
  rw [Real.sq_sqrt (by linarith)]
  linarith [sq_pos_of_ne_zero hs0]

/-- Positivity of `KStar` on `(0, 1)`. -/
lemma KStar_pos {s : ℝ} (hs : s ∈ Ioo 0 1) : 0 < KStar s :=
  KStar_pos_of_sq_lt_one hs.1.ne' (by nlinarith [hs.1, hs.2])

/-- Global positivity of `EStar`. -/
lemma EStar_pos (s : ℝ) : 0 < EStar s := by rw [EStar_def]; exact TauCeti.Real.legendreEc_pos _

/-- Positivity of `KOfZ` on `(0, 1)`. -/
lemma KOfZ_pos {z : ℝ} (hz : z ∈ Ioo 0 1) : 0 < KOfZ z := by
  rw [KOfZ_eq_KStar]; exact KStar_pos ⟨sq_pos_of_pos hz.1, by nlinarith [hz.1, hz.2]⟩

/-- Global positivity of `EOfZ`. -/
lemma EOfZ_pos (z : ℝ) : 0 < EOfZ z := by rw [EOfZ_def]; exact TauCeti.Real.legendreEc_pos _

/-- Analyticity of `s ↦ g (1 - s²)` on `(0, 1)` when `g` is analytic on `(-1, 1)`. -/
private lemma analyticOnNhd_comp_one_sub_sq {g : ℝ → ℝ}
    (hg : AnalyticOnNhd ℝ g (Ioo (-1) 1)) :
    AnalyticOnNhd ℝ (fun s ↦ g (1 - s ^ 2)) (Ioo 0 1) :=
  hg.comp (fun _ _ ↦ analyticAt_const.sub (analyticAt_id.pow 2)) fun s hs ↦ by
    have hs1 : s ^ 2 < 1 := by nlinarith [hs.1, hs.2]
    have hs0 : 0 < s ^ 2 := sq_pos_of_pos hs.1
    exact ⟨by linarith, by linarith⟩

/-- Real-analyticity of `KStar` on `(0, 1)`. -/
theorem analyticOnNhd_KStar : AnalyticOnNhd ℝ KStar (Ioo 0 1) := by
  have hcomp := analyticOnNhd_comp_one_sub_sq
    (TauCeti.analyticOnNhd_integral_one_sub_mul_sin_sq_rpow_neg (1 / 2 : ℝ))
  refine hcomp.congr isOpen_Ioo fun s hs ↦ ?_
  have hs_nn : 0 ≤ 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
  simp only [KStar_def, TauCeti.Real.legendreK_def, TauCeti.Real.legendreF_def,
    Real.sq_sqrt hs_nn, neg_div]

/-- Real-analyticity of `EStar` on `(0, 1)`. -/
theorem analyticOnNhd_EStar : AnalyticOnNhd ℝ EStar (Ioo 0 1) := by
  have hcomp := analyticOnNhd_comp_one_sub_sq
    (TauCeti.analyticOnNhd_integral_one_sub_mul_sin_sq_rpow_neg (-1 / 2 : ℝ))
  refine hcomp.congr isOpen_Ioo fun s hs ↦ ?_
  have hs_nn : 0 ≤ 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
  simp only [EStar_def, TauCeti.Real.legendreEc_def, TauCeti.Real.legendreE_def,
    Real.sq_sqrt hs_nn, neg_div, neg_neg]

/-- Analyticity of `z ↦ g (z²)` on `(0, 1)` when `g` is analytic on `(0, 1)`. -/
private lemma analyticOnNhd_comp_sq {g : ℝ → ℝ} (hg : AnalyticOnNhd ℝ g (Ioo 0 1)) :
    AnalyticOnNhd ℝ (fun z ↦ g (z ^ 2)) (Ioo 0 1) :=
  hg.comp (fun _ _ ↦ analyticAt_id.pow 2) fun z hz ↦
    ⟨sq_pos_of_pos hz.1, by nlinarith [hz.1, hz.2]⟩

/-- Real-analyticity of `KOfZ` on `(0, 1)`. -/
theorem analyticOnNhd_KOfZ : AnalyticOnNhd ℝ KOfZ (Ioo 0 1) :=
  (analyticOnNhd_comp_sq analyticOnNhd_KStar).congr isOpen_Ioo fun z _ ↦ (KOfZ_eq_KStar z).symm

/-- Real-analyticity of `EOfZ` on `(0, 1)`. -/
theorem analyticOnNhd_EOfZ : AnalyticOnNhd ℝ EOfZ (Ioo 0 1) :=
  (analyticOnNhd_comp_sq analyticOnNhd_EStar).congr isOpen_Ioo fun z _ ↦ (EOfZ_eq_EStar z).symm

end BasicAnalytic

/-! ### 2. Picard–Fuchs First-Order ODEs in `s` and `z` -/

section PicardFuchsODEs

/-- Derivative of the complementary modulus `s ↦ √(1 - s²)` on `(0, 1)`. -/
private lemma hasDerivAt_sqrt_one_sub_sq {s : ℝ} (hs : s ∈ Ioo 0 1) :
    HasDerivAt (fun t : ℝ ↦ Real.sqrt (1 - t ^ 2))
      (-(2 * s) / (2 * Real.sqrt (1 - s ^ 2))) s := by
  have hs_pos : 0 < 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
  exact (((hasDerivAt_pow 2 s).const_sub 1).congr_deriv (by simp)).sqrt hs_pos.ne'

/-- Picard–Fuchs derivative formula for `KStar` on `(0, 1)`. -/
theorem hasDerivAt_KStar {s : ℝ} (hs : s ∈ Ioo 0 1) :
    HasDerivAt KStar ((s ^ 2 * KStar s - EStar s) / (s * (1 - s ^ 2))) s := by
  have hs_pos : 0 < 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
  have hk_pos : 0 < Real.sqrt (1 - s ^ 2) := Real.sqrt_pos.mpr hs_pos
  have hk_sq : Real.sqrt (1 - s ^ 2) ^ 2 = 1 - s ^ 2 := Real.sq_sqrt hs_pos.le
  have hk_lt : Real.sqrt (1 - s ^ 2) ^ 2 < 1 := by rw [hk_sq]; linarith [sq_pos_of_pos hs.1]
  have hK := (TauCeti.Real.hasDerivAt_legendreK hk_lt).scomp s (hasDerivAt_sqrt_one_sub_sq hs)
  have heq : (TauCeti.Real.legendreK ∘ fun t : ℝ ↦ Real.sqrt (1 - t ^ 2)) = KStar := by
    ext t; exact (KStar_def t).symm
  rw [heq] at hK
  refine hK.congr_deriv ?_
  rw [← KStar_def, ← EStar_def, hk_sq, show 1 - (1 - s ^ 2) = s ^ 2 by ring, smul_eq_mul]
  field_simp [hs.1.ne', hs_pos.ne', hk_pos.ne']; rw [hk_sq]; ring

/-- Picard–Fuchs derivative formula for `EStar` on `(0, 1)`. -/
theorem hasDerivAt_EStar {s : ℝ} (hs : s ∈ Ioo 0 1) :
    HasDerivAt EStar (s * (KStar s - EStar s) / (1 - s ^ 2)) s := by
  have hs_pos : 0 < 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
  have hk_pos : 0 < Real.sqrt (1 - s ^ 2) := Real.sqrt_pos.mpr hs_pos
  have hk_sq : Real.sqrt (1 - s ^ 2) ^ 2 = 1 - s ^ 2 := Real.sq_sqrt hs_pos.le
  have hk_lt : Real.sqrt (1 - s ^ 2) ^ 2 < 1 := by rw [hk_sq]; linarith [sq_pos_of_pos hs.1]
  have hE := (TauCeti.Real.hasDerivAt_legendreEc hk_lt).scomp s (hasDerivAt_sqrt_one_sub_sq hs)
  have heq : (TauCeti.Real.legendreEc ∘ fun t : ℝ ↦ Real.sqrt (1 - t ^ 2)) = EStar := by
    ext t; exact (EStar_def t).symm
  rw [heq] at hE
  refine hE.congr_deriv ?_
  rw [← KStar_def, ← EStar_def, smul_eq_mul]
  field_simp [hs_pos.ne', hk_pos.ne']; rw [hk_sq]; ring

/-- Picard–Fuchs derivative formula for `KOfZ` when `z ≠ 0` and `z ^ 2 < 1`. -/
theorem hasDerivAt_KOfZ {z : ℝ} (hz0 : z ≠ 0) (hz1 : z ^ 2 < 1) :
    HasDerivAt KOfZ ((2 * z ^ 4 * KOfZ z - 2 * EOfZ z) / (z * (1 - z ^ 4))) z := by
  have hs : z ^ 2 ∈ Ioo (0 : ℝ) 1 := ⟨sq_pos_of_ne_zero hz0, hz1⟩
  have hsq : HasDerivAt (fun w : ℝ ↦ w ^ 2) (2 * z) z := by simpa using hasDerivAt_pow 2 z
  have hcomp := (hasDerivAt_KStar hs).scomp_of_eq z hsq rfl
  have heq : (KStar ∘ fun w : ℝ ↦ w ^ 2) = KOfZ := by ext w; exact (KOfZ_eq_KStar w).symm
  rw [heq] at hcomp
  refine hcomp.congr_deriv ?_
  rw [← KOfZ_eq_KStar, ← EOfZ_eq_EStar, smul_eq_mul]
  have hz4 : 1 - z ^ 4 ≠ 0 := by nlinarith [hz1, sq_nonneg z]
  field_simp [hz0, hz4]

/-- Quadratic control of `EOfZ` near `z = 0`. -/
private lemma abs_EOfZ_sub_one_le {w : ℝ} (hw : w ^ 2 < 1) :
    |EOfZ w - 1| ≤ π / 2 * w ^ 2 := by
  have hw4 : 0 ≤ 1 - w ^ 4 := by nlinarith [sq_nonneg w]
  have hE : EOfZ w = ∫ θ in (0 : ℝ)..π / 2, Real.sqrt (1 - (1 - w ^ 4) * Real.sin θ ^ 2) := by
    rw [EOfZ_def, TauCeti.Real.legendreEc_def, TauCeti.Real.legendreE_def, Real.sq_sqrt hw4]
    exact intervalIntegral.integral_congr fun θ _ ↦ (Real.sqrt_eq_rpow _).symm
  have hcos_int : ∫ θ in (0 : ℝ)..π / 2, Real.cos θ = 1 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ ↦ Real.hasDerivAt_sin θ)
      (Real.continuous_cos.intervalIntegrable _ _)]; simp
  have hup_int : ∫ θ in (0 : ℝ)..π / 2, (Real.cos θ + w ^ 2) = 1 + π / 2 * w ^ 2 := by
    rw [intervalIntegral.integral_add (Real.continuous_cos.intervalIntegrable _ _)
      intervalIntegrable_const, hcos_int, intervalIntegral.integral_const, smul_eq_mul]; ring
  have hpi : (0 : ℝ) ≤ π / 2 := by positivity
  have hcont : Continuous fun θ : ℝ ↦ Real.sqrt (1 - (1 - w ^ 4) * Real.sin θ ^ 2) :=
    (continuous_const.sub (continuous_const.mul (Real.continuous_sin.pow 2))).sqrt
  have hid (θ : ℝ) : 1 - (1 - w ^ 4) * Real.sin θ ^ 2 =
      Real.cos θ ^ 2 + w ^ 4 * Real.sin θ ^ 2 := by nlinarith [Real.sin_sq_add_cos_sq θ]
  have hlow : 1 ≤ EOfZ w := by
    rw [← hcos_int, hE]
    refine intervalIntegral.integral_mono_on hpi (Real.continuous_cos.intervalIntegrable _ _)
      (hcont.intervalIntegrable _ _) fun θ hθ ↦ ?_
    have hc : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, pi_pos], hθ.2⟩
    conv_lhs => rw [← Real.sqrt_sq hc]
    rw [hid θ]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (w ^ 2), sq_nonneg (Real.sin θ)])
  have hup : EOfZ w ≤ 1 + π / 2 * w ^ 2 := by
    rw [← hup_int, hE]
    refine intervalIntegral.integral_mono_on hpi (hcont.intervalIntegrable _ _)
      ((Real.continuous_cos.add continuous_const).intervalIntegrable _ _) fun θ hθ ↦ ?_
    have hc : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, pi_pos], hθ.2⟩
    have hle : Real.cos θ ^ 2 + w ^ 4 * Real.sin θ ^ 2 ≤ (Real.cos θ + w ^ 2) ^ 2 := by
      have hs1 : Real.sin θ ^ 2 ≤ 1 := Real.sin_sq_le_one θ
      nlinarith [sq_nonneg (w ^ 2), mul_nonneg hc (sq_nonneg w)]
    rw [hid θ]; exact (Real.sqrt_le_sqrt hle).trans_eq (Real.sqrt_sq (by positivity))
  rw [abs_of_nonneg (sub_nonneg.mpr hlow)]; linarith

/-- Derivative of `EOfZ` at `z = 0` vanishes. -/
private lemma hasDerivAt_EOfZ_zero : HasDerivAt EOfZ 0 0 := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hE0 : EOfZ 0 = 1 := by rw [EOfZ_def]; simp [TauCeti.Real.legendreEc_one]
  have hbound : ∀ᶠ w in 𝓝[≠] (0 : ℝ), ‖slope EOfZ 0 w‖ ≤ π / 2 * |w| := by
    have hmem : Ioo (-1 : ℝ) 1 ∈ 𝓝[≠] (0 : ℝ) :=
      nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds ⟨by norm_num, by norm_num⟩)
    filter_upwards [hmem, self_mem_nhdsWithin] with w hw hw0
    rw [slope_def_field, sub_zero, hE0, Real.norm_eq_abs, abs_div]
    calc
      |EOfZ w - 1| / |w| ≤ (π / 2 * w ^ 2) / |w| := div_le_div_of_nonneg_right
        (abs_EOfZ_sub_one_le (by nlinarith [hw.1, hw.2])) (abs_nonneg w)
      _ = π / 2 * |w| := by rw [← sq_abs w]; field_simp [abs_ne_zero.mpr hw0]
  have hlim : Tendsto (fun w : ℝ ↦ π / 2 * |w|) (𝓝[≠] 0) (𝓝 0) := by
    have hc : ContinuousAt (fun w : ℝ ↦ π / 2 * |w|) 0 :=
      continuousAt_const.mul continuous_abs.continuousAt
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  exact squeeze_zero_norm' hbound hlim

/-- Picard–Fuchs derivative formula for `EOfZ` on `z ^ 2 < 1` (including `z = 0`). -/
theorem hasDerivAt_EOfZ {z : ℝ} (hz1 : z ^ 2 < 1) :
    HasDerivAt EOfZ (2 * z ^ 3 * (KOfZ z - EOfZ z) / (1 - z ^ 4)) z := by
  rcases eq_or_ne z 0 with rfl | hz0
  · simpa using hasDerivAt_EOfZ_zero
  have hs : z ^ 2 ∈ Ioo (0 : ℝ) 1 := ⟨sq_pos_of_ne_zero hz0, hz1⟩
  have hsq : HasDerivAt (fun w : ℝ ↦ w ^ 2) (2 * z) z := by simpa using hasDerivAt_pow 2 z
  have hcomp := (hasDerivAt_EStar hs).scomp_of_eq z hsq rfl
  have heq : (EStar ∘ fun w : ℝ ↦ w ^ 2) = EOfZ := by ext w; exact (EOfZ_eq_EStar w).symm
  rw [heq] at hcomp
  refine hcomp.congr_deriv ?_
  rw [← KOfZ_eq_KStar, ← EOfZ_eq_EStar, smul_eq_mul]
  have hz4 : 1 - z ^ 4 ≠ 0 := by nlinarith [hz1, sq_nonneg z]
  field_simp [hz4]

end PicardFuchsODEs

/-! ### 3. Boundary Asymptotics at `0⁺` and Linear Independence Over `ℝ[s]` -/

section LinearIndependence

/-- Complementary modulus `s ↦ √(1 - s²)` maps `𝓝[>] 0` into `𝓝[<] 1`. -/
private lemma tendsto_sqrt_one_sub_sq_nhdsGT_zero :
    Tendsto (fun s : ℝ ↦ Real.sqrt (1 - s ^ 2)) (𝓝[>] 0) (𝓝[<] 1) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · have hc : ContinuousAt (fun s : ℝ ↦ Real.sqrt (1 - s ^ 2)) 0 :=
      (continuousAt_const.sub (continuousAt_id.pow 2)).sqrt
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
    change Real.sqrt (1 - s ^ 2) < 1
    rw [Real.sqrt_lt' zero_lt_one]; linarith [sq_pos_of_pos hs.1]

/-- Logarithmic singularity of `KStar s` as `s → 0⁺`. -/
theorem tendsto_KStar_sub_log_nhdsGT_zero :
    Tendsto (fun s : ℝ ↦ KStar s - Real.log (4 / s)) (𝓝[>] 0) (𝓝 0) := by
  have h := TauCeti.Real.tendsto_legendreK_sub_log_nhdsLT_one.comp
    tendsto_sqrt_one_sub_sq_nhdsGT_zero
  refine h.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
  have hs_nn : 0 ≤ 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
  simp only [Function.comp_def, KStar_def]
  rw [Real.sq_sqrt hs_nn, show 1 - (1 - s ^ 2) = s ^ 2 by ring, Real.sqrt_sq hs.1.le]

/-- Divergence `KStar s → +∞` as `s → 0⁺`. -/
theorem tendsto_KStar_nhdsGT_zero : Tendsto KStar (𝓝[>] 0) atTop := by
  have hdiv : Tendsto (fun s : ℝ ↦ 4 / s) (𝓝[>] 0) atTop := by
    simpa only [div_eq_mul_inv] using tendsto_inv_nhdsGT_zero.const_mul_atTop zero_lt_four
  have hlog : Tendsto (fun s : ℝ ↦ Real.log (4 / s)) (𝓝[>] 0) atTop :=
    Real.tendsto_log_atTop.comp hdiv
  exact (tendsto_KStar_sub_log_nhdsGT_zero.add_atTop hlog).congr (fun s ↦ by ring)

/-- Vanishing `s * KStar s → 0` as `s → 0⁺`. -/
theorem tendsto_mul_KStar_nhdsGT_zero : Tendsto (fun s : ℝ ↦ s * KStar s) (𝓝[>] 0) (𝓝 0) := by
  have hid : Tendsto (fun s : ℝ ↦ s) (𝓝[>] 0) (𝓝 0) :=
    continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds
  have h1 : Tendsto (fun s : ℝ ↦ s * (KStar s - Real.log (4 / s))) (𝓝[>] 0) (𝓝 0) := by
    simpa using hid.mul tendsto_KStar_sub_log_nhdsGT_zero
  have h2 : Tendsto (fun s : ℝ ↦ s * Real.log 4) (𝓝[>] 0) (𝓝 0) := by
    simpa using hid.mul tendsto_const_nhds
  have h3 : Tendsto (fun s : ℝ ↦ s * Real.log s) (𝓝[>] 0) (𝓝 0) := by
    simpa using (Real.continuous_mul_log.continuousAt (x := 0)).tendsto.mono_left
      nhdsWithin_le_nhds
  have hcomb := (h1.add h2).sub h3
  rw [add_zero, sub_zero] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
  rw [Real.log_div four_ne_zero hs.1.ne']; ring

/-- Boundary limit `EStar s → 1` as `s → 0⁺`. -/
theorem tendsto_EStar_nhdsGT_zero : Tendsto EStar (𝓝[>] 0) (𝓝 1) := by
  have h := TauCeti.Real.tendsto_legendreEc_nhds_one.comp
    (tendsto_sqrt_one_sub_sq_nhdsGT_zero.mono_right nhdsWithin_le_nhds)
  exact h.congr (fun s ↦ (EStar_def s).symm)

private lemma tendsto_sq_nhdsGT_zero : Tendsto (fun z : ℝ ↦ z ^ 2) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · simpa using
      ((continuous_pow 2 : Continuous fun z : ℝ ↦ z ^ 2).continuousAt (x := 0)).tendsto.mono_left
        nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with z hz
    exact sq_pos_of_pos hz

/-- Divergence `KOfZ z → +∞` as `z → 0⁺`. -/
theorem tendsto_KOfZ_nhdsGT_zero : Tendsto KOfZ (𝓝[>] 0) atTop :=
  (tendsto_KStar_nhdsGT_zero.comp tendsto_sq_nhdsGT_zero).congr fun z ↦ (KOfZ_eq_KStar z).symm

/-- Vanishing `z * KOfZ z → 0` as `z → 0⁺`. -/
private lemma tendsto_mul_KOfZ_nhdsGT_zero :
    Tendsto (fun z : ℝ ↦ z * KOfZ z) (𝓝[>] 0) (𝓝 0) := by
  have hid : Tendsto (fun z : ℝ ↦ z) (𝓝[>] 0) (𝓝 0) :=
    continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds
  have h1 : Tendsto (fun z : ℝ ↦ z * (KStar (z ^ 2) - Real.log (4 / z ^ 2))) (𝓝[>] 0) (𝓝 0) := by
    simpa using hid.mul (tendsto_KStar_sub_log_nhdsGT_zero.comp tendsto_sq_nhdsGT_zero)
  have h2 : Tendsto (fun z : ℝ ↦ z * Real.log 4) (𝓝[>] 0) (𝓝 0) := by
    simpa using hid.mul tendsto_const_nhds
  have h3 : Tendsto (fun z : ℝ ↦ (2 : ℝ) * (z * Real.log z)) (𝓝[>] 0) (𝓝 0) := by
    simpa using tendsto_const_nhds.mul
      ((Real.continuous_mul_log.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds)
  have hcomb := (h1.add h2).sub h3
  rw [add_zero, sub_zero] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with z hz
  rw [KOfZ_eq_KStar, Real.log_div four_ne_zero (pow_ne_zero 2 hz.1.ne'), Real.log_pow]
  push_cast
  ring

/-- Boundary limit `EOfZ z → 1` as `z → 0⁺`. -/
private lemma tendsto_EOfZ_nhdsGT_zero : Tendsto EOfZ (𝓝[>] 0) (𝓝 1) :=
  (tendsto_EStar_nhdsGT_zero.comp tendsto_sq_nhdsGT_zero).congr fun z ↦ (EOfZ_eq_EStar z).symm

/-- A real polynomial vanishing on `(0, 1)` is the zero polynomial. -/
private lemma poly_eq_zero_of_eqOn_Ioo {P : Polynomial ℝ}
    (hP : ∀ s ∈ Ioo (0 : ℝ) 1, P.eval s = 0) : P = 0 :=
  Polynomial.eq_zero_of_infinite_isRoot P
    ((Set.Ioo_infinite zero_lt_one).mono fun s hs ↦ hP s hs)

private lemma linearIndependent_elliptic_aux {Kf Ef : ℝ → ℝ}
    (hKpos : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < Kf x)
    (hEpos : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < Ef x)
    (hKtop : Tendsto Kf (𝓝[>] 0) atTop)
    (hxK : Tendsto (fun x : ℝ ↦ x * Kf x) (𝓝[>] 0) (𝓝 0))
    (hE1 : Tendsto Ef (𝓝[>] 0) (𝓝 1))
    (A B : Polynomial ℝ) (h : ∀ x ∈ Ioo (0 : ℝ) 1, A.eval x * Kf x + B.eval x * Ef x = 0) :
    A = 0 ∧ B = 0 := by
  by_cases hA : A = 0
  · refine ⟨hA, poly_eq_zero_of_eqOn_Ioo fun s hs ↦ ?_⟩
    have hs' := h s hs; rw [hA, Polynomial.eval_zero, zero_mul, zero_add] at hs'
    exact (mul_eq_zero.mp hs').resolve_right (hEpos s hs).ne'
  by_cases hB : B = 0
  · refine ⟨poly_eq_zero_of_eqOn_Ioo fun s hs ↦ ?_, hB⟩
    have hs' := h s hs; rw [hB, Polynomial.eval_zero, zero_mul, add_zero] at hs'
    exact (mul_eq_zero.mp hs').resolve_right (hKpos s hs).ne'
  exfalso
  obtain ⟨A₁, hA_eq, hA₁_ndvd⟩ :=
    Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd A hA 0
  obtain ⟨B₁, hB_eq, hB₁_ndvd⟩ :=
    Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd B hB 0
  have hA₁ : A₁.eval 0 ≠ 0 := fun h0 ↦ hA₁_ndvd (Polynomial.dvd_iff_isRoot.mpr h0)
  have hB₁ : B₁.eval 0 ≠ 0 := fun h0 ↦ hB₁_ndvd (Polynomial.dvd_iff_isRoot.mpr h0)
  rw [Polynomial.C_0, sub_zero] at hA_eq hB_eq
  set a := A.rootMultiplicity 0
  set b := B.rootMultiplicity 0
  have hA1t : Tendsto (fun s : ℝ ↦ A₁.eval s) (𝓝[>] 0) (𝓝 (A₁.eval 0)) :=
    A₁.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hB1t : Tendsto (fun s : ℝ ↦ B₁.eval s) (𝓝[>] 0) (𝓝 (B₁.eval 0)) :=
    B₁.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  rcases le_or_gt a b with hab | hba
  · have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ),
        Kf s = -(s ^ (b - a) * B₁.eval s * Ef s) / A₁.eval s := by
      have hA_ne : ∀ᶠ s in 𝓝[>] (0 : ℝ), A₁.eval s ≠ 0 :=
        A₁.continuous.continuousAt.eventually_ne hA₁ |>.filter_mono nhdsWithin_le_nhds
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one, hA_ne] with s hs hAs
      have hsub := h s hs; rw [hA_eq, hB_eq] at hsub
      simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X] at hsub
      have hpow : s ^ a * s ^ (b - a) = s ^ b := by rw [← pow_add, Nat.add_sub_of_le hab]
      have hfact : s ^ a * (A₁.eval s * Kf s + s ^ (b - a) * B₁.eval s * Ef s) = 0 := by
        calc
          s ^ a * (A₁.eval s * Kf s + s ^ (b - a) * B₁.eval s * Ef s)
              = s ^ a * A₁.eval s * Kf s +
                  (s ^ a * s ^ (b - a)) * B₁.eval s * Ef s := by ring
          _ = 0 := by rw [hpow]; exact hsub
      have hsum0 := (mul_eq_zero.mp hfact).resolve_left (pow_ne_zero a hs.1.ne')
      field_simp [hAs]; linarith
    have hpow : Tendsto (fun s : ℝ ↦ s ^ (b - a)) (𝓝[>] 0) (𝓝 (0 ^ (b - a))) :=
      (continuous_pow (b - a)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hnum : Tendsto (fun s : ℝ ↦ -(s ^ (b - a) * B₁.eval s * Ef s)) (𝓝[>] 0)
        (𝓝 (-(0 ^ (b - a) * B₁.eval 0 * 1))) :=
      ((hpow.mul hB1t).mul hE1).neg
    exact not_tendsto_nhds_of_tendsto_atTop hKtop _
      ((hnum.div hA1t hA₁).congr' (hev.mono fun _ hs ↦ hs.symm))
  · have hzero : Tendsto
        (fun s : ℝ ↦ s ^ (a - b - 1) * A₁.eval s * (s * Kf s) + B₁.eval s * Ef s)
        (𝓝[>] 0) (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
      have hsub := h s hs; rw [hA_eq, hB_eq] at hsub
      simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X] at hsub
      have hpow : s ^ b * s ^ (a - b - 1) * s = s ^ a := by
        rw [mul_assoc, ← pow_succ, ← pow_add]; congr 1; omega
      have hfact : s ^ b * (s ^ (a - b - 1) * A₁.eval s * (s * Kf s) +
          B₁.eval s * Ef s) = 0 := by
        calc
          s ^ b * (s ^ (a - b - 1) * A₁.eval s * (s * Kf s) + B₁.eval s * Ef s)
              = (s ^ b * s ^ (a - b - 1) * s) * A₁.eval s * Kf s +
                  s ^ b * B₁.eval s * Ef s := by ring
          _ = 0 := by rw [hpow]; exact hsub
      exact ((mul_eq_zero.mp hfact).resolve_left (pow_ne_zero b hs.1.ne')).symm
    have hpow : Tendsto (fun s : ℝ ↦ s ^ (a - b - 1)) (𝓝[>] 0) (𝓝 (0 ^ (a - b - 1))) :=
      (continuous_pow (a - b - 1)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hlim : Tendsto
        (fun s : ℝ ↦ s ^ (a - b - 1) * A₁.eval s * (s * Kf s) + B₁.eval s * Ef s)
        (𝓝[>] 0) (𝓝 (B₁.eval 0)) := by
      simpa using ((hpow.mul hA1t).mul hxK).add (hB1t.mul hE1)
    exact hB₁ (tendsto_nhds_unique hlim hzero)

/-- Linear independence of `KStar` and `EStar` over `ℝ[s]` on `(0, 1)`. -/
theorem linearIndependent_KStar_EStar_poly (A B : Polynomial ℝ)
    (h : ∀ s ∈ Ioo (0 : ℝ) 1, A.eval s * KStar s + B.eval s * EStar s = 0) :
    A = 0 ∧ B = 0 :=
  linearIndependent_elliptic_aux (fun _ hs ↦ KStar_pos hs) (fun s _ ↦ EStar_pos s)
    tendsto_KStar_nhdsGT_zero tendsto_mul_KStar_nhdsGT_zero tendsto_EStar_nhdsGT_zero A B h

/-- Linear independence of `KOfZ` and `EOfZ` over `ℝ[z]` on `(0, 1)`. -/
theorem linearIndependent_KOfZ_EOfZ_poly (A B : Polynomial ℝ)
    (h : ∀ z ∈ Ioo (0 : ℝ) 1, A.eval z * KOfZ z + B.eval z * EOfZ z = 0) :
    A = 0 ∧ B = 0 :=
  linearIndependent_elliptic_aux (fun _ hz ↦ KOfZ_pos hz) (fun z _ ↦ EOfZ_pos z)
    tendsto_KOfZ_nhdsGT_zero tendsto_mul_KOfZ_nhdsGT_zero tendsto_EOfZ_nhdsGT_zero A B h

end LinearIndependence

/-! ### 4. Higher-Order Derivative Iteration on `(-1, 1) \ {0}` and `(0, 1)` -/

section IteratedDerivatives

/-- On an open subset `s ⊆ ℝ`, `iteratedDeriv (l + 1) f` agrees with `iteratedDeriv l f'`
whenever `HasDerivAt f (f' x) x` holds for every `x ∈ s`. -/
theorem iteratedDeriv_eqOn_succ_of_hasDerivAt {s : Set ℝ} (hs : IsOpen s) {f f' : ℝ → ℝ}
    (hf : ∀ x ∈ s, HasDerivAt f (f' x) x) (l : ℕ) :
    Set.EqOn (iteratedDeriv (l + 1) f) (iteratedDeriv l f') s := by
  rw [iteratedDeriv_succ']
  exact Set.EqOn.iteratedDeriv_of_isOpen (fun x hx ↦ (hf x hx).deriv) hs l

/-- Degree bound for `(X - X ^ 5) * P.derivative`. -/
private lemma natDegree_X_sub_X_pow_five_mul_derivative_le (P : Polynomial ℝ) :
    ((X - X ^ 5) * P.derivative).natDegree ≤ P.natDegree + 4 := by
  by_cases hP : P.natDegree = 0
  · rw [Polynomial.derivative_eq_zero.mpr hP, mul_zero, Polynomial.natDegree_zero]
    exact Nat.zero_le _
  · have hdeg1 : (X - X ^ 5 : Polynomial ℝ).natDegree ≤ 5 :=
      (Polynomial.natDegree_sub_le _ _).trans (by simp)
    have hdeg2 : P.derivative.natDegree ≤ P.natDegree - 1 := Polynomial.natDegree_derivative_le P
    exact Polynomial.natDegree_mul_le.trans (by omega)

/-- First polynomial update in the `z`-derivative recurrence. -/
private def zStepP (r : ℕ) (P Q : Polynomial ℝ) : Polynomial ℝ :=
  (C (5 * (r : ℝ) + 2) * X ^ 4 - C (r : ℝ)) * P + (X - X ^ 5) * P.derivative +
    C 2 * X ^ 4 * Q

/-- Second polynomial update in the `z`-derivative recurrence. -/
private def zStepQ (r : ℕ) (P Q : Polynomial ℝ) : Polynomial ℝ :=
  (C (5 * (r : ℝ) - 2) * X ^ 4 - C (r : ℝ)) * Q + (X - X ^ 5) * Q.derivative - C 2 * P

private lemma natDegree_zStepP_le (r : ℕ) {P Q : Polynomial ℝ} {dP dQ : ℕ}
    (hP : P.natDegree ≤ dP) (hQ : Q.natDegree ≤ dQ) (hQP : dQ ≤ dP) :
    (zStepP r P Q).natDegree ≤ dP + 4 := by
  have h1 : (C (5 * (r : ℝ) + 2) * X ^ 4 - C (r : ℝ) : Polynomial ℝ).natDegree ≤ 4 :=
    (Polynomial.natDegree_sub_le _ _).trans
      (max_le ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)) (by simp))
  have h24 : (C (2 : ℝ) * X ^ 4).natDegree ≤ 4 :=
    (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
  have t1 := Polynomial.natDegree_mul_le.trans (Nat.add_le_add h1 hP)
  have t2 := (natDegree_X_sub_X_pow_five_mul_derivative_le P).trans (Nat.add_le_add_right hP 4)
  have t3 := Polynomial.natDegree_mul_le.trans (Nat.add_le_add h24 hQ)
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ((Polynomial.natDegree_add_le _ _).trans
    (max_le (by omega) t2)) (by omega))

private lemma natDegree_zStepQ_le (r : ℕ) {P Q : Polynomial ℝ} {dP dQ : ℕ}
    (hP : P.natDegree ≤ dP) (hQ : Q.natDegree ≤ dQ) (hPQ : dP ≤ dQ + 4) :
    (zStepQ r P Q).natDegree ≤ dQ + 4 := by
  have h1 : (C (5 * (r : ℝ) - 2) * X ^ 4 - C (r : ℝ) : Polynomial ℝ).natDegree ≤ 4 :=
    (Polynomial.natDegree_sub_le _ _).trans
      (max_le ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)) (by simp))
  have t1 := Polynomial.natDegree_mul_le.trans (Nat.add_le_add h1 hQ)
  have t2 := (natDegree_X_sub_X_pow_five_mul_derivative_le Q).trans (Nat.add_le_add_right hQ 4)
  have t3 := (Polynomial.natDegree_C_mul_le (2 : ℝ) P).trans (hP.trans hPQ)
  exact (Polynomial.natDegree_sub_le _ _).trans (max_le ((Polynomial.natDegree_add_le _ _).trans
    (max_le (by omega) t2)) t3)

/-- Single-step differentiation of `(P KOfZ + Q EOfZ) / (z^r (1 - z^4)^r)` on `(-1, 1) \ {0}`. -/
private lemma hasDerivAt_zRat_elliptic_step (r : ℕ) (P Q : Polynomial ℝ) {z : ℝ}
    (hz : z ∈ Ioo (-1 : ℝ) 1 \ {0}) :
    HasDerivAt
      (fun w ↦ (P.eval w * KOfZ w + Q.eval w * EOfZ w) / (w ^ r * (1 - w ^ 4) ^ r))
      (((zStepP r P Q).eval z * KOfZ z + (zStepQ r P Q).eval z * EOfZ z) /
        (z ^ (r + 1) * (1 - z ^ 4) ^ (r + 1))) z := by
  have hz0 : z ≠ 0 := hz.2
  have hz_sq : z ^ 2 < 1 := by nlinarith [hz.1.1, hz.1.2]
  have hz4 : 1 - z ^ 4 ≠ 0 := by nlinarith [hz_sq, sq_nonneg z]
  have hnum := ((P.hasDerivAt z).mul (hasDerivAt_KOfZ hz0 hz_sq)).add
    ((Q.hasDerivAt z).mul (hasDerivAt_EOfZ hz_sq))
  have hbase : HasDerivAt (fun w : ℝ ↦ w * (1 - w ^ 4)) (1 - 5 * z ^ 4) z := by
    have h4 : HasDerivAt (fun w : ℝ ↦ 1 - w ^ 4) (-(4 * z ^ 3)) z := by
      simpa using (hasDerivAt_pow 4 z).const_sub 1
    exact ((hasDerivAt_id' z).mul h4).congr_deriv (by ring)
  have hden0 : HasDerivAt (fun w : ℝ ↦ (w * (1 - w ^ 4)) ^ r)
      ((r : ℝ) * (z * (1 - z ^ 4)) ^ (r - 1) * (1 - 5 * z ^ 4)) z :=
    (hbase.pow r).congr_deriv (by ring)
  have hden : HasDerivAt (fun w : ℝ ↦ w ^ r * (1 - w ^ 4) ^ r)
      ((r : ℝ) * (z * (1 - z ^ 4)) ^ (r - 1) * (1 - 5 * z ^ 4)) z :=
    hden0.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun w ↦ (mul_pow w (1 - w ^ 4) r).symm)
  have hDr : z ^ r * (1 - z ^ 4) ^ r ≠ 0 := mul_ne_zero (pow_ne_zero r hz0) (pow_ne_zero r hz4)
  refine (hnum.div hden hDr).congr_deriv ?_
  have hpow : (r : ℝ) * (z * (1 - z ^ 4)) ^ (r - 1) =
      (r : ℝ) * (z ^ r * (1 - z ^ 4) ^ r) / (z * (1 - z ^ 4)) := by
    rcases r with _ | r
    · simp
    · simp only [Nat.succ_sub_one, Nat.cast_succ, mul_pow, pow_succ]
      field_simp [hz0, hz4]
  simp only [zStepP, zStepQ, Pi.add_apply, Pi.mul_apply, Polynomial.eval_add, Polynomial.eval_sub,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow]
  rw [hpow, pow_succ z r, pow_succ (1 - z ^ 4) r]
  field_simp [hz0, hz4, pow_ne_zero r hz0, pow_ne_zero r hz4]
  ring

/-- Auxiliary `z`-derivative iteration tracking `(dP, dQ)` with `dQ ≤ dP ≤ dQ + 4`. -/
private lemma lemma_3_1_aux (l r : ℕ) (P Q : Polynomial ℝ) {dP dQ : ℕ}
    (hP : P.natDegree ≤ dP) (hQ : Q.natDegree ≤ dQ) (hQP : dQ ≤ dP) (hPQ : dP ≤ dQ + 4) :
    ∃ Pl Ql : Polynomial ℝ,
      Pl.natDegree ≤ dP + 4 * l ∧
      Ql.natDegree ≤ dQ + 4 * l ∧
      ∀ z ∈ Ioo (-1 : ℝ) 1 \ {0},
        iteratedDeriv l
            (fun w ↦ (P.eval w * KOfZ w + Q.eval w * EOfZ w) / (w ^ r * (1 - w ^ 4) ^ r)) z =
          (Pl.eval z * KOfZ z + Ql.eval z * EOfZ z) / (z ^ (r + l) * (1 - z ^ 4) ^ (r + l)) := by
  induction l generalizing r P Q dP dQ with
  | zero => exact ⟨P, Q, by omega, by omega, fun z _ ↦ by simp⟩
  | succ l ih =>
    obtain ⟨Pl, Ql, hPl_deg, hQl_deg, hval⟩ := ih (r + 1) (zStepP r P Q) (zStepQ r P Q)
      (natDegree_zStepP_le r hP hQ hQP) (natDegree_zStepQ_le r hP hQ hPQ)
      (Nat.add_le_add_right hQP 4) (by omega)
    refine ⟨Pl, Ql, by omega, by omega, fun z hz ↦ ?_⟩
    have hidx : r + 1 + l = r + (l + 1) := by omega
    have hstep := iteratedDeriv_eqOn_succ_of_hasDerivAt (isOpen_Ioo.sdiff isClosed_singleton)
      (fun w hw ↦ hasDerivAt_zRat_elliptic_step r P Q hw) l hz
    rw [hstep, hval z hz, hidx]

/-- Higher-order derivative formula for polynomial combinations of `KOfZ` and `EOfZ` on
`(-1, 1) \ {0}` with sharp balanced degree bounds under
`Q.natDegree ≤ P.natDegree ≤ Q.natDegree + 4`. -/
theorem lemma_3_1_balanced (l : ℕ) (P Q : Polynomial ℝ) (hQP : Q.natDegree ≤ P.natDegree)
    (hPQ : P.natDegree ≤ Q.natDegree + 4) :
    ∃ Pl Ql : Polynomial ℝ,
      Pl.natDegree ≤ P.natDegree + 4 * l ∧
      Ql.natDegree ≤ Q.natDegree + 4 * l ∧
      ∀ z ∈ Ioo (-1 : ℝ) 1, z ≠ 0 →
        iteratedDeriv l (fun w ↦ P.eval w * KOfZ w + Q.eval w * EOfZ w) z =
          (Pl.eval z * KOfZ z + Ql.eval z * EOfZ z) / (z ^ l * (1 - z ^ 4) ^ l) := by
  obtain ⟨Pl, Ql, h1, h2, h3⟩ := lemma_3_1_aux l 0 P Q le_rfl le_rfl hQP hPQ
  exact ⟨Pl, Ql, h1, h2, fun z hz hz0 ↦ by simpa using h3 z ⟨hz, hz0⟩⟩

/-- General higher-order derivative formula for polynomial combinations of `KOfZ` and `EOfZ` on
`(-1, 1) \ {0}`. -/
theorem lemma_3_1_general (l : ℕ) (P Q : Polynomial ℝ) :
    ∃ Pl Ql : Polynomial ℝ,
      Pl.natDegree ≤ max P.natDegree Q.natDegree + 4 * l ∧
      Ql.natDegree ≤ max P.natDegree Q.natDegree + 4 * l ∧
      ∀ z ∈ Ioo (-1 : ℝ) 1, z ≠ 0 →
        iteratedDeriv l (fun w ↦ P.eval w * KOfZ w + Q.eval w * EOfZ w) z =
          (Pl.eval z * KOfZ z + Ql.eval z * EOfZ z) / (z ^ l * (1 - z ^ 4) ^ l) := by
  obtain ⟨Pl, Ql, h1, h2, h3⟩ :=
    lemma_3_1_aux l 0 P Q (le_max_left _ _) (le_max_right _ _) le_rfl (Nat.le_add_right _ 4)
  exact ⟨Pl, Ql, h1, h2, fun z hz hz0 ↦ by simpa using h3 z ⟨hz, hz0⟩⟩

/-- Degree bound for `X * (1 - X ^ 2) * A.derivative`. -/
private lemma natDegree_X_mul_one_sub_X_sq_mul_derivative_le (A : Polynomial ℝ) :
    (X * (1 - X ^ 2) * A.derivative).natDegree ≤ A.natDegree + 2 := by
  by_cases hA : A.natDegree = 0
  · rw [Polynomial.derivative_eq_zero.mpr hA, mul_zero, Polynomial.natDegree_zero]
    exact Nat.zero_le _
  · have h2 : (1 - X ^ 2 : Polynomial ℝ).natDegree ≤ 2 :=
      (Polynomial.natDegree_sub_le _ _).trans (by simp)
    have hdeg1 : (X * (1 - X ^ 2) : Polynomial ℝ).natDegree ≤ 3 :=
      Polynomial.natDegree_mul_le.trans (Nat.add_le_add (by simp) h2)
    have hdeg2 : A.derivative.natDegree ≤ A.natDegree - 1 := Polynomial.natDegree_derivative_le A
    exact Polynomial.natDegree_mul_le.trans (by omega)

/-- First polynomial update in the `s`-derivative recurrence. -/
private def sStepA (α₀ : ℝ) (r : ℕ) (A B : Polynomial ℝ) : Polynomial ℝ :=
  (C (α₀ - (r : ℝ)) * (1 - X ^ 2) + C (2 * (r : ℝ) + 1) * X ^ 2) * A +
    X * (1 - X ^ 2) * A.derivative + X ^ 2 * B

/-- Second polynomial update in the `s`-derivative recurrence. -/
private def sStepB (α₀ : ℝ) (r : ℕ) (A B : Polynomial ℝ) : Polynomial ℝ :=
  (C (α₀ - (r : ℝ)) * (1 - X ^ 2) + C (2 * (r : ℝ) - 1) * X ^ 2) * B +
    X * (1 - X ^ 2) * B.derivative - A

private lemma natDegree_coeff2_le (a b : ℝ) :
    (C a * (1 - X ^ 2) + C b * X ^ 2 : Polynomial ℝ).natDegree ≤ 2 := by
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
  · exact (Polynomial.natDegree_C_mul_le _ _).trans
      ((Polynomial.natDegree_sub_le _ _).trans (by simp))
  · exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)

private lemma natDegree_sStepA_le (α₀ : ℝ) (r : ℕ) {A B : Polynomial ℝ} {dA dB : ℕ}
    (hA : A.natDegree ≤ dA) (hB : B.natDegree ≤ dB) (hBA : dB ≤ dA) :
    (sStepA α₀ r A B).natDegree ≤ dA + 2 := by
  have hc := natDegree_coeff2_le (α₀ - (r : ℝ)) (2 * (r : ℝ) + 1)
  have t1 := Polynomial.natDegree_mul_le.trans (Nat.add_le_add hc hA)
  have t2 := (natDegree_X_mul_one_sub_X_sq_mul_derivative_le A).trans (Nat.add_le_add_right hA 2)
  have hX2 : (X ^ 2 : Polynomial ℝ).natDegree ≤ 2 := by simp
  have t3 := Polynomial.natDegree_mul_le.trans (Nat.add_le_add hX2 hB)
  exact (Polynomial.natDegree_add_le _ _).trans (max_le ((Polynomial.natDegree_add_le _ _).trans
    (max_le (by omega) t2)) (by omega))

private lemma natDegree_sStepB_le (α₀ : ℝ) (r : ℕ) {A B : Polynomial ℝ} {dA dB : ℕ}
    (hA : A.natDegree ≤ dA) (hB : B.natDegree ≤ dB) (hAB : dA ≤ dB + 2) :
    (sStepB α₀ r A B).natDegree ≤ dB + 2 := by
  have hc := natDegree_coeff2_le (α₀ - (r : ℝ)) (2 * (r : ℝ) - 1)
  have t1 := Polynomial.natDegree_mul_le.trans (Nat.add_le_add hc hB)
  have t2 := (natDegree_X_mul_one_sub_X_sq_mul_derivative_le B).trans (Nat.add_le_add_right hB 2)
  have t3 : A.natDegree ≤ dB + 2 := hA.trans hAB
  exact (Polynomial.natDegree_sub_le _ _).trans (max_le ((Polynomial.natDegree_add_le _ _).trans
    (max_le (by omega) t2)) t3)

/-- Single-step differentiation of `s ^ (α₀ - r) * (1 - s²) ^ (-r) * (A KStar + B EStar)`. -/
private lemma hasDerivAt_halfPow_elliptic_step (α₀ : ℝ) (r : ℕ) (A B : Polynomial ℝ) {s : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt
      (fun t ↦ t ^ (α₀ - (r : ℝ)) * (1 - t ^ 2) ^ (-(r : ℝ)) *
        (A.eval t * KStar t + B.eval t * EStar t))
      (s ^ (α₀ - ((r + 1 : ℕ) : ℝ)) * (1 - s ^ 2) ^ (-((r + 1 : ℕ) : ℝ)) *
        ((sStepA α₀ r A B).eval s * KStar s + (sStepB α₀ r A B).eval s * EStar s)) s := by
  have hs0 : 0 < s := hs.1
  have hs_sq : 0 < 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
  have hp1 : HasDerivAt (fun t : ℝ ↦ t ^ (α₀ - (r : ℝ)))
      ((α₀ - (r : ℝ)) * s ^ (α₀ - (r : ℝ) - 1)) s :=
    Real.hasDerivAt_rpow_const (Or.inl hs0.ne')
  have hsub : HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2) (-(2 * s)) s := by
    simpa using (hasDerivAt_pow 2 s).const_sub 1
  have hp2 : HasDerivAt (fun t : ℝ ↦ (1 - t ^ 2) ^ (-(r : ℝ)))
      ((-(2 * s)) * (-(r : ℝ)) * (1 - s ^ 2) ^ (-(r : ℝ) - 1)) s :=
    hsub.rpow_const (Or.inl hs_sq.ne')
  have hW := ((A.hasDerivAt s).mul (hasDerivAt_KStar hs)).add
    ((B.hasDerivAt s).mul (hasDerivAt_EStar hs))
  refine ((hp1.mul hp2).mul hW).congr_deriv ?_
  have he1 : α₀ - (r : ℝ) - 1 = α₀ - ((r + 1 : ℕ) : ℝ) := by push_cast; ring
  have he2 : -(r : ℝ) - 1 = -((r + 1 : ℕ) : ℝ) := by push_cast; ring
  have hs_split : s ^ (α₀ - (r : ℝ)) = s * s ^ (α₀ - ((r + 1 : ℕ) : ℝ)) := by
    have ha : α₀ - (r : ℝ) = 1 + (α₀ - ((r + 1 : ℕ) : ℝ)) := by push_cast; ring
    rw [ha, Real.rpow_add hs0, Real.rpow_one]
  have hq_split : (1 - s ^ 2) ^ (-(r : ℝ)) =
      (1 - s ^ 2) * (1 - s ^ 2) ^ (-((r + 1 : ℕ) : ℝ)) := by
    have ha : -(r : ℝ) = 1 + (-((r + 1 : ℕ) : ℝ)) := by push_cast; ring
    rw [ha, Real.rpow_add hs_sq, Real.rpow_one]
  simp only [sStepA, sStepB, Pi.add_apply, Pi.mul_apply, Polynomial.eval_add, Polynomial.eval_sub,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow,
    Polynomial.eval_one]
  rw [he1, he2, hs_split, hq_split]
  field_simp [hs0.ne', hs_sq.ne']
  ring

/-- Auxiliary `s`-derivative iteration tracking `(dA, dB)` with `dB ≤ dA ≤ dB + 2`. -/
private lemma iteratedDeriv_halfPow_elliptic_aux (α₀ : ℝ) (l r : ℕ) (A B : Polynomial ℝ)
    {dA dB : ℕ} (hA : A.natDegree ≤ dA) (hB : B.natDegree ≤ dB) (hAB : dA ≤ dB + 2)
    (hBA : dB ≤ dA) :
    ∃ Al Bl : Polynomial ℝ,
      Al.natDegree ≤ dA + 2 * l ∧
      Bl.natDegree ≤ dB + 2 * l ∧
      ∀ s ∈ Ioo (0 : ℝ) 1,
        iteratedDeriv l
            (fun t ↦ t ^ (α₀ - (r : ℝ)) * (1 - t ^ 2) ^ (-(r : ℝ)) *
              (A.eval t * KStar t + B.eval t * EStar t)) s =
          s ^ (α₀ - ((r + l : ℕ) : ℝ)) * (1 - s ^ 2) ^ (-((r + l : ℕ) : ℝ)) *
            (Al.eval s * KStar s + Bl.eval s * EStar s) := by
  induction l generalizing r A B dA dB with
  | zero => exact ⟨A, B, by omega, by omega, fun s _ ↦ by simp⟩
  | succ l ih =>
    obtain ⟨Al, Bl, hAl_deg, hBl_deg, hval⟩ := ih (r + 1) (sStepA α₀ r A B) (sStepB α₀ r A B)
      (natDegree_sStepA_le α₀ r hA hB hBA) (natDegree_sStepB_le α₀ r hA hB hAB)
      (Nat.add_le_add_right hAB 2) (Nat.add_le_add_right hBA 2)
    refine ⟨Al, Bl, by omega, by omega, fun s hs ↦ ?_⟩
    have hidx : r + 1 + l = r + (l + 1) := by omega
    have hstep := iteratedDeriv_eqOn_succ_of_hasDerivAt isOpen_Ioo
      (fun t ht ↦ hasDerivAt_halfPow_elliptic_step α₀ r A B ht) l hs
    rw [hstep, hval s hs, hidx]

/-- Higher-order `s`-derivative formula for `s ^ α₀ * (A(s) KStar(s) + B(s) EStar(s))` on `(0, 1)`
with sharp degree bounds under `dB ≤ dA ≤ dB + 2`. -/
theorem iteratedDeriv_halfPow_elliptic (α₀ : ℝ) (l : ℕ) (A B : Polynomial ℝ) {dA dB : ℕ}
    (hA : A.natDegree ≤ dA) (hB : B.natDegree ≤ dB) (hAB : dA ≤ dB + 2) (hBA : dB ≤ dA) :
    ∃ Al Bl : Polynomial ℝ,
      Al.natDegree ≤ dA + 2 * l ∧
      Bl.natDegree ≤ dB + 2 * l ∧
      ∀ s ∈ Ioo (0 : ℝ) 1,
        iteratedDeriv l (fun t ↦ t ^ α₀ * (A.eval t * KStar t + B.eval t * EStar t)) s =
          s ^ (α₀ - (l : ℝ)) * (1 - s ^ 2) ^ (-(l : ℝ)) *
            (Al.eval s * KStar s + Bl.eval s * EStar s) := by
  obtain ⟨Al, Bl, h1, h2, h3⟩ :=
    iteratedDeriv_halfPow_elliptic_aux α₀ l 0 A B hA hB hAB hBA
  exact ⟨Al, Bl, h1, h2, fun s hs ↦ by simpa using h3 s hs⟩

/-- General higher-order `s`-derivative formula for `s ^ α₀ * (A(s) KStar(s) + B(s) EStar(s))`
on `(0, 1)`. -/
theorem iteratedDeriv_halfPow_elliptic_general (α₀ : ℝ) (l : ℕ) (A B : Polynomial ℝ) :
    ∃ Al Bl : Polynomial ℝ,
      Al.natDegree ≤ max A.natDegree B.natDegree + 2 * l ∧
      Bl.natDegree ≤ max A.natDegree B.natDegree + 2 * l ∧
      ∀ s ∈ Ioo (0 : ℝ) 1,
        iteratedDeriv l (fun t ↦ t ^ α₀ * (A.eval t * KStar t + B.eval t * EStar t)) s =
          s ^ (α₀ - (l : ℝ)) * (1 - s ^ 2) ^ (-(l : ℝ)) *
            (Al.eval s * KStar s + Bl.eval s * EStar s) :=
  iteratedDeriv_halfPow_elliptic α₀ l A B (le_max_left _ _) (le_max_right _ _)
    (Nat.le_add_right _ 2) le_rfl

end IteratedDerivatives

end Papers.arxiv_2503_09004
