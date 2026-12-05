module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sanju Mandal, Molla Basir Ahamed, "Results
   on Logarithmic Coefficients for the Class of Bounded Turning Functions", arXiv:2502.02898v1,
   https://arxiv.org/abs/2502.02898v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.PositiveRealPart
public import PaperLib.Analysis.Complex.UnivalentDistortion.AreaTheorem
public import PaperLib.Analysis.Prestarlike.Basic
public import PaperLib.Analysis.UnivalentFunctions.Subordination
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.Analytic.OfScalars

/-!
# Core Definitions for Bounded Turning Functions Associated with a Bean-Shaped Domain

This module defines the bean-shaped domain mapping
$\mathfrak{B}(z) = \sqrt{1 + \tanh z} = \sqrt{2 / (1 + e^{-2z})}$, the subclass
$\mathcal{BT}_{\mathfrak{B}}$ of bounded turning functions whose derivatives are subordinate to
$\mathfrak{B}$, the disc primitive and extremal functions, the Carathéodory coefficient bridge,
and rotation invariance for $\mathcal{BT}_{\mathfrak{B}}$ (`arXiv:2502.02898v1`).

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2502_02898

open Complex Metric Set
open scoped Topology ENNReal NNReal

private lemma eball_zero_one_eq_ball : Metric.eball (0 : ℂ) 1 = Metric.ball (0 : ℂ) 1 := by
  simpa using (Metric.eball_ofReal (x := (0 : ℂ)) (ε := 1))

private lemma contDiffAt_of_differentiableOn {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1)) :
    ContDiffAt ℂ (⊤ : WithTop ℕ∞) f 0 :=
  (hf.analyticOnNhd isOpen_ball 0 (mem_ball_self one_pos)).contDiffAt

private lemma iteratedDeriv_zero_of_eqOn {f g : ℂ → ℂ} (heq : EqOn f g (ball 0 1)) (n : ℕ) :
    iteratedDeriv n f 0 = iteratedDeriv n g 0 := by
  have hev : f =ᶠ[𝓝 (0 : ℂ)] g :=
    Filter.eventually_of_mem (ball_mem_nhds 0 one_pos) fun _ hz ↦ heq hz
  exact hev.iteratedDeriv_eq n

/-! ### The Bean-Shaped Domain Mapping `beanMap` -/

/-- The bean-shaped domain mapping $\mathfrak{B}(z) = \sqrt{1 + \tanh z} = \sqrt{2 / (1 + e^{-2z})}$
defined via the principal branch of the complex logarithm. -/
noncomputable def beanMap (z : ℂ) : ℂ :=
  Complex.exp ((1 / 2 : ℂ) * Complex.log (2 / (1 + Complex.exp (-2 * z))))

/-- Unapplied definitional equation for `beanMap`. -/
theorem beanMap_def :
    beanMap = fun z ↦ Complex.exp ((1 / 2 : ℂ) * Complex.log (2 / (1 + Complex.exp (-2 * z)))) := by
  rfl

/-- Pointwise evaluation formula for `beanMap`. -/
@[simp]
theorem beanMap_apply (z : ℂ) :
    beanMap z = Complex.exp ((1 / 2 : ℂ) * Complex.log (2 / (1 + Complex.exp (-2 * z)))) := by
  rfl

/-- Normalization at the origin: $\mathfrak{B}(0) = 1$. -/
theorem beanMap_zero : beanMap 0 = 1 := by
  simp only [beanMap_apply, mul_zero, Complex.exp_zero]; norm_num

private lemma exp_lt_of_pow_lt {u b : ℝ} {k m : ℕ} (hb : 0 ≤ b)
    (hu : (k : ℝ) * u < (m : ℝ)) (hpow : (2.72 : ℝ) ^ m < b ^ k) :
    Real.exp u < b := by
  have he : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
  have h1 : (Real.exp u) ^ k < b ^ k := by
    calc (Real.exp u) ^ k = Real.exp ((k : ℝ) * u) := (Real.exp_nat_mul u k).symm
      _ < Real.exp (m : ℝ) := Real.exp_lt_exp.mpr hu
      _ = (Real.exp 1) ^ m := by rw [← Real.exp_nat_mul, mul_one]
      _ ≤ (2.72 : ℝ) ^ m := pow_le_pow_left₀ (Real.exp_pos 1).le he.le m
      _ < b ^ k := hpow
  by_contra h
  push Not at h
  exact (pow_le_pow_left₀ hb h k).not_gt h1

/-- On the open unit disc, the denominator `1 + exp (-2 * z)` has strictly positive real part. -/
theorem re_one_add_exp_neg_two_mul_pos {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    0 < (1 + Complex.exp (-2 * z)).re := by
  have hz1 : z.re ^ 2 + z.im ^ 2 < 1 := by
    have hnorm : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have hsq : ‖z‖ ^ 2 < 1 := by nlinarith [norm_nonneg z]
    rwa [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq] at hsq
  have hre : (1 + Complex.exp (-2 * z)).re =
      1 + Real.exp (-2 * z.re) * Real.cos (2 * |z.im|) := by
    have hm : (-2 * z).re = -2 * z.re ∧ (-2 * z).im = -2 * z.im := by
      simp [Complex.mul_re, Complex.mul_im]
    rw [Complex.add_re, Complex.one_re, Complex.exp_re, hm.1, hm.2]
    congr 2
    rw [show -2 * z.im = -(2 * z.im) by ring, Real.cos_neg]
    rcases le_or_gt 0 z.im with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg h, show 2 * -z.im = -(2 * z.im) by ring, Real.cos_neg]
  rw [hre]
  set x := z.re
  set y := |z.im|
  have hy0 : 0 ≤ y := abs_nonneg z.im
  have hy1 : y < 1 := by
    have : y ^ 2 < 1 := by
      simpa [y, sq_abs] using lt_of_le_of_lt (le_add_of_nonneg_left (sq_nonneg x)) hz1
    nlinarith
  have hxy : x ^ 2 + y ^ 2 < 1 := by simpa [x, y, sq_abs] using hz1
  have hpi : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  by_cases h1 : y ≤ Real.pi / 4
  · have hcos : 0 ≤ Real.cos (2 * y) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
    linarith [mul_nonneg (Real.exp_pos (-2 * x)).le hcos]
  · push Not at h1
    have hneg_cos : -Real.cos (2 * y) ≤ 2 * y - Real.pi / 2 := by
      rw [← Real.sin_sub_pi_div_two]
      exact Real.sin_le (by linarith)
    suffices hmul : Real.exp (-2 * x) * (-Real.cos (2 * y)) < 1 by linarith
    have hexp_pos : 0 < Real.exp (-2 * x) := Real.exp_pos _
    by_cases h2 : y ≤ 0.85
    · have hx : -2 * x < 1.24 := by nlinarith
      have hexp : Real.exp (-2 * x) < 4 :=
        exp_lt_of_pow_lt (k := 4) (m := 5) (by norm_num) (by norm_num; linarith) (by norm_num)
      nlinarith
    · push Not at h2
      by_cases h3 : y ≤ 0.93
      · have hx : -2 * x < 1.06 := by nlinarith
        have hexp : Real.exp (-2 * x) < 3.1 :=
          exp_lt_of_pow_lt (k := 10) (m := 11) (by norm_num) (by norm_num; linarith) (by norm_num)
        nlinarith
      · push Not at h3
        have hx : -2 * x < 0.74 := by nlinarith
        have hexp : Real.exp (-2 * x) < 2.25 :=
          exp_lt_of_pow_lt (k := 4) (m := 3) (by norm_num) (by norm_num; linarith) (by norm_num)
        nlinarith

private lemma one_add_exp_neg_two_mul_ne_zero {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    1 + Complex.exp (-2 * z) ≠ 0 := fun h ↦ by
  have hpos := re_one_add_exp_neg_two_mul_pos hz
  rw [h, Complex.zero_re] at hpos
  exact lt_irrefl 0 hpos

private lemma re_two_div_one_add_exp_pos {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    0 < (2 / (1 + Complex.exp (-2 * z))).re := by
  set u := 1 + Complex.exp (-2 * z)
  have hu : 0 < u.re := re_one_add_exp_neg_two_mul_pos hz
  have hns : 0 < Complex.normSq u := Complex.normSq_pos.mpr (one_add_exp_neg_two_mul_ne_zero hz)
  have hre : (2 / u).re = 2 * u.re / Complex.normSq u := by
    rw [div_eq_mul_inv, Complex.mul_re, Complex.inv_re, Complex.inv_im]
    simp [mul_div_assoc]
  rw [hre]; positivity

private lemma two_div_one_add_exp_ne_zero {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    2 / (1 + Complex.exp (-2 * z)) ≠ 0 := fun h ↦ by
  have hpos := re_two_div_one_add_exp_pos hz
  rw [h, Complex.zero_re] at hpos
  exact lt_irrefl 0 hpos

/-- On the open unit disc, `beanMap z ^ 2 = 2 / (1 + exp (-2 * z))`. -/
theorem beanMap_sq_eq {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    beanMap z ^ 2 = 2 / (1 + Complex.exp (-2 * z)) := by
  rw [beanMap_apply, ← Complex.exp_nat_mul]
  have hmul : ((2 : ℕ) : ℂ) * ((1 / 2 : ℂ) * Complex.log (2 / (1 + Complex.exp (-2 * z)))) =
      Complex.log (2 / (1 + Complex.exp (-2 * z))) := by push_cast; ring
  rw [hmul, Complex.exp_log (two_div_one_add_exp_ne_zero hz)]

/-- On the open unit disc, `beanMap z = (1 + tanh z) ^ (1 / 2)`. -/
theorem beanMap_eq_cpow_one_add_tanh {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    beanMap z = (1 + Complex.tanh z) ^ (1 / 2 : ℂ) := by
  have hne_den : 1 + Complex.exp (-2 * z) ≠ 0 := one_add_exp_neg_two_mul_ne_zero hz
  have hcosh_eq : Complex.cosh z = Complex.exp z * (1 + Complex.exp (-2 * z)) / 2 := by
    rw [Complex.cosh, mul_add, mul_one, ← Complex.exp_add]; congr 2; ring
  have hcosh_ne : Complex.cosh z ≠ 0 := by
    rw [hcosh_eq]
    exact div_ne_zero (mul_ne_zero (Complex.exp_ne_zero z) hne_den) two_ne_zero
  have htanh : 1 + Complex.tanh z = 2 / (1 + Complex.exp (-2 * z)) := by
    rw [Complex.tanh_eq_sinh_div_cosh, one_add_div hcosh_ne, Complex.cosh_add_sinh, hcosh_eq]
    field_simp [Complex.exp_ne_zero z, hne_den]
  rw [htanh, Complex.cpow_def_of_ne_zero (two_div_one_add_exp_ne_zero hz), beanMap_apply, mul_comm]

/-- On the open unit disc, `beanMap z` has strictly positive real part. -/
theorem re_beanMap_pos {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : 0 < (beanMap z).re := by
  set w := 2 / (1 + Complex.exp (-2 * z))
  have harg : |w.arg| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (re_two_div_one_add_exp_pos hz))
  rw [beanMap_apply, Complex.exp_re]
  have him : ((1 / 2 : ℂ) * Complex.log w).im = w.arg / 2 := by
    rw [Complex.mul_im, Complex.log_im]; norm_num; ring
  rw [him]
  have hcos : 0 < Real.cos (w.arg / 2) := by
    apply Real.cos_pos_of_mem_Ioo
    have habs := abs_lt.mp harg
    constructor <;> linarith [Real.pi_pos]
  exact mul_pos (Real.exp_pos _) hcos

private lemma beanMap_ne_zero {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : beanMap z ≠ 0 := fun h ↦ by
  have hpos := re_beanMap_pos hz
  rw [h, Complex.zero_re] at hpos
  exact lt_irrefl 0 hpos

/-- `beanMap` is complex differentiable on the open unit disc. -/
theorem differentiableOn_beanMap : DifferentiableOn ℂ beanMap (ball 0 1) := by
  intro z hz
  have hden : DifferentiableAt ℂ (fun ζ : ℂ ↦ 1 + Complex.exp (-2 * ζ)) z :=
    (differentiableAt_const _).add (Complex.differentiableAt_exp.comp z
      ((differentiableAt_const _).mul differentiableAt_id))
  have hw : DifferentiableAt ℂ (fun ζ : ℂ ↦ 2 / (1 + Complex.exp (-2 * ζ))) z :=
    (differentiableAt_const _).div hden (one_add_exp_neg_two_mul_ne_zero hz)
  have hlog : DifferentiableAt ℂ (fun ζ : ℂ ↦ Complex.log (2 / (1 + Complex.exp (-2 * ζ)))) z :=
    hw.clog (Or.inl (re_two_div_one_add_exp_pos hz))
  exact (Complex.differentiableAt_exp.comp z
    ((differentiableAt_const _).mul hlog)).differentiableWithinAt

/-- `beanMap` belongs to the normalized Carathéodory class $\mathcal{P}$. -/
theorem isNormalizedCaratheodory_beanMap : IsNormalizedCaratheodory beanMap := by
  rw [isNormalizedCaratheodory_iff, isCaratheodoryOnDisc_iff]
  exact ⟨⟨differentiableOn_beanMap, fun _ hz ↦ (re_beanMap_pos hz).le⟩, beanMap_zero⟩

/-- First-order polynomial ODE satisfied by `beanMap` on the open unit disc:
$\mathfrak{B}'(z) = \mathfrak{B}(z) - \tfrac{1}{2} \mathfrak{B}(z)^3$. -/
theorem deriv_beanMap_eqOn :
    EqOn (deriv beanMap) (fun z ↦ beanMap z - beanMap z ^ 3 / 2) (ball 0 1) := by
  intro z hz
  have hB : DifferentiableAt ℂ beanMap z :=
    differentiableOn_beanMap.differentiableAt (isOpen_ball.mem_nhds hz)
  have hsq_eq : (fun ζ ↦ beanMap ζ ^ 2) =ᶠ[𝓝 z] (fun ζ ↦ 2 / (1 + Complex.exp (-2 * ζ))) :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) fun _ hζ ↦ beanMap_sq_eq hζ
  have hlhs : HasDerivAt (fun ζ ↦ beanMap ζ ^ 2) (2 * beanMap z * deriv beanMap z) z := by
    convert hB.hasDerivAt.pow 2 using 1; ring
  have hden_d : HasDerivAt (fun ζ ↦ 1 + Complex.exp (-2 * ζ)) (-2 * Complex.exp (-2 * z)) z := by
    have h1 : HasDerivAt (fun ζ : ℂ ↦ -2 * ζ) (-2) z := by
      simpa using (hasDerivAt_id z).const_mul (-2 : ℂ)
    simpa [mul_comm] using h1.cexp.const_add (1 : ℂ)
  have hrhs : HasDerivAt (fun ζ ↦ 2 / (1 + Complex.exp (-2 * ζ)))
      (4 * Complex.exp (-2 * z) / (1 + Complex.exp (-2 * z)) ^ 2) z := by
    convert (hasDerivAt_const z (2 : ℂ)).div hden_d (one_add_exp_neg_two_mul_ne_zero hz) using 1
    ring
  have heq : 2 * beanMap z * deriv beanMap z =
      4 * Complex.exp (-2 * z) / (1 + Complex.exp (-2 * z)) ^ 2 :=
    hlhs.unique (hrhs.congr_of_eventuallyEq hsq_eq)
  have hexp_rel : 4 * Complex.exp (-2 * z) / (1 + Complex.exp (-2 * z)) ^ 2 =
      2 * beanMap z * (beanMap z - beanMap z ^ 3 / 2) := by
    have hstep : 2 * beanMap z * (beanMap z - beanMap z ^ 3 / 2) =
        beanMap z ^ 2 * (2 - beanMap z ^ 2) := by ring
    rw [hstep, beanMap_sq_eq hz]
    set u := Complex.exp (-2 * z)
    have hu : 1 + u ≠ 0 := one_add_exp_neg_two_mul_ne_zero hz
    field_simp [hu]; ring
  rw [hexp_rel] at heq
  exact mul_left_cancel₀ (mul_ne_zero two_ne_zero (beanMap_ne_zero hz)) heq

private lemma taylorCoeffZero_of_bean_ode {ω h : ℂ → ℂ}
    (hω_diff : DifferentiableOn ℂ ω (ball 0 1)) (hh_diff : DifferentiableOn ℂ h (ball 0 1))
    (hh0 : h 0 = 1)
    (hode : EqOn (deriv h) (fun z ↦ deriv ω z * (h z - h z ^ 3 / 2)) (ball 0 1)) :
    let w := taylorCoeffZero ω
    taylorCoeffZero h 1 = w 1 / 2 ∧
      taylorCoeffZero h 2 = w 2 / 2 - w 1 ^ 2 / 8 ∧
      taylorCoeffZero h 3 = w 3 / 2 - w 1 * w 2 / 4 - 5 / 48 * w 1 ^ 3 ∧
      taylorCoeffZero h 4 =
        w 4 / 2 - w 1 * w 3 / 4 - w 2 ^ 2 / 8 - 5 / 16 * w 1 ^ 2 * w 2 + 17 / 384 * w 1 ^ 4 := by
  intro w
  have hω'_cd : ContDiffAt ℂ (⊤ : WithTop ℕ∞) (deriv ω) 0 :=
    contDiffAt_of_differentiableOn (hω_diff.deriv isOpen_ball)
  have hh_cd : ContDiffAt ℂ (⊤ : WithTop ℕ∞) h 0 := contDiffAt_of_differentiableOn hh_diff
  have hpow2_cd : ContDiffAt ℂ (⊤ : WithTop ℕ∞) (fun z ↦ h z ^ 2) 0 := hh_cd.pow 2
  have hpow3_cd : ContDiffAt ℂ (⊤ : WithTop ℕ∞) (fun z ↦ h z ^ 3) 0 := hh_cd.pow 3
  have hg_cd : ContDiffAt ℂ (⊤ : WithTop ℕ∞) (fun z ↦ h z - h z ^ 3 / 2) 0 :=
    hh_cd.sub (hpow3_cd.div_const 2)
  have hiter : ∀ k : ℕ,
      iteratedDeriv (k + 1) h 0 =
        ∑ i ∈ Finset.range (k + 1),
          (k.choose i : ℂ) * iteratedDeriv (i + 1) ω 0 *
            iteratedDeriv (k - i) (fun z ↦ h z - h z ^ 3 / 2) 0 := by
    intro k
    rw [iteratedDeriv_succ', iteratedDeriv_zero_of_eqOn hode k]
    change iteratedDeriv k (deriv ω * fun z ↦ h z - h z ^ 3 / 2) 0 = _
    rw [iteratedDeriv_mul (hω'_cd.of_le le_top) (hg_cd.of_le le_top)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [iteratedDeriv_succ']
  have hm2 : (fun z ↦ h z ^ 2) = h * h := by ext z; simp [sq]
  have hm3 : (fun z ↦ h z ^ 3) = h * fun z ↦ h z ^ 2 := by ext z; simp [pow_succ']
  have hp2_1 : iteratedDeriv 1 (fun z ↦ h z ^ 2) 0 = 2 * deriv h 0 := by
    rw [hm2, iteratedDeriv_mul (hh_cd.of_le le_top) (hh_cd.of_le le_top)]
    simp [Finset.sum_range_succ, hh0]; ring
  have hp2_2 : iteratedDeriv 2 (fun z ↦ h z ^ 2) 0 =
      2 * deriv h 0 ^ 2 + 2 * iteratedDeriv 2 h 0 := by
    rw [hm2, iteratedDeriv_mul (hh_cd.of_le le_top) (hh_cd.of_le le_top)]
    simp [Finset.sum_range_succ, hh0]; ring
  have hp2_3 : iteratedDeriv 3 (fun z ↦ h z ^ 2) 0 =
      6 * deriv h 0 * iteratedDeriv 2 h 0 + 2 * iteratedDeriv 3 h 0 := by
    rw [hm2, iteratedDeriv_mul (hh_cd.of_le le_top) (hh_cd.of_le le_top)]
    simp [Finset.sum_range_succ, hh0]; ring
  have hp3_1 : iteratedDeriv 1 (fun z ↦ h z ^ 3) 0 = 3 * deriv h 0 := by
    rw [hm3, iteratedDeriv_mul (hh_cd.of_le le_top) (hpow2_cd.of_le le_top)]
    simp [Finset.sum_range_succ, hh0, hp2_1]; ring
  have hp3_2 : iteratedDeriv 2 (fun z ↦ h z ^ 3) 0 =
      6 * deriv h 0 ^ 2 + 3 * iteratedDeriv 2 h 0 := by
    rw [hm3, iteratedDeriv_mul (hh_cd.of_le le_top) (hpow2_cd.of_le le_top)]
    simp [Finset.sum_range_succ, hh0, hp2_1, hp2_2]; ring
  have hp3_3 : iteratedDeriv 3 (fun z ↦ h z ^ 3) 0 =
      6 * deriv h 0 ^ 3 + 18 * deriv h 0 * iteratedDeriv 2 h 0 + 3 * iteratedDeriv 3 h 0 := by
    rw [hm3, iteratedDeriv_mul (hh_cd.of_le le_top) (hpow2_cd.of_le le_top)]
    simp [Finset.sum_range_succ, hh0, hp2_1, hp2_2, hp2_3]; ring
  have hg_eq : ∀ k : ℕ, iteratedDeriv k (fun z ↦ h z - h z ^ 3 / 2) 0 =
      iteratedDeriv k h 0 - iteratedDeriv k (fun z ↦ h z ^ 3) 0 / 2 := by
    intro k
    change iteratedDeriv k (h - fun z ↦ h z ^ 3 / 2) 0 = _
    rw [iteratedDeriv_sub (hh_cd.of_le le_top) ((hpow3_cd.div_const 2).of_le le_top)]
    have hdiv : iteratedDeriv k (fun z ↦ h z ^ 3 / 2) 0 =
        iteratedDeriv k (fun z ↦ h z ^ 3) 0 / 2 := by
      have hc := iteratedDeriv_const_mul (n := k) (c := (2 : ℂ)⁻¹) (f := fun z ↦ h z ^ 3) (x := 0)
        (hpow3_cd.of_le le_top)
      have heq : (fun z ↦ h z ^ 3 / 2) = fun z ↦ (2 : ℂ)⁻¹ * h z ^ 3 := by
        ext z; rw [div_eq_inv_mul]
      rw [heq, hc, div_eq_inv_mul]
    rw [hdiv]
  have hg1 : iteratedDeriv 1 (fun z ↦ h z - h z ^ 3 / 2) 0 = -(1 / 2 : ℂ) * deriv h 0 := by
    rw [hg_eq 1, iteratedDeriv_one, hp3_1]; ring
  have hg2 : iteratedDeriv 2 (fun z ↦ h z - h z ^ 3 / 2) 0 =
      -3 * deriv h 0 ^ 2 - (1 / 2 : ℂ) * iteratedDeriv 2 h 0 := by
    rw [hg_eq 2, hp3_2]; ring
  have hg3 : iteratedDeriv 3 (fun z ↦ h z - h z ^ 3 / 2) 0 =
      -3 * deriv h 0 ^ 3 - 9 * deriv h 0 * iteratedDeriv 2 h 0 -
        (1 / 2 : ℂ) * iteratedDeriv 3 h 0 := by
    rw [hg_eq 3, hp3_3]; ring
  have hh1_d := hiter 0
  have hh2_d := hiter 1
  have hh3_d := hiter 2
  have hh4_d := hiter 3
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    hg1, hg2, hg3] at hh1_d hh2_d hh3_d hh4_d
  norm_num [Nat.choose] at hh1_d hh2_d hh3_d hh4_d
  rw [hh0] at hh1_d hh2_d hh3_d hh4_d
  rw [hh1_d] at hh2_d hh3_d hh4_d
  rw [hh2_d] at hh3_d hh4_d
  rw [hh3_d] at hh4_d
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [taylorCoeffZero_one, w]; rw [hh1_d]; ring
  · simp only [taylorCoeffZero_def, w, Nat.factorial]; rw [hh2_d]; norm_num; ring
  · simp only [taylorCoeffZero_def, w, Nat.factorial]; rw [hh3_d]; norm_num; ring
  · simp only [taylorCoeffZero_def, w, Nat.factorial]; rw [hh4_d]; norm_num; ring

private lemma taylorCoeffZero_beanMap_all :
    taylorCoeffZero beanMap 1 = 1 / 2 ∧
      taylorCoeffZero beanMap 2 = -1 / 8 ∧
      taylorCoeffZero beanMap 3 = -5 / 48 ∧
      taylorCoeffZero beanMap 4 = 17 / 384 := by
  have hode : EqOn (deriv beanMap)
      (fun z ↦ deriv (id : ℂ → ℂ) z * (beanMap z - beanMap z ^ 3 / 2)) (ball 0 1) := by
    intro z hz
    dsimp only
    rw [deriv_id, one_mul]
    exact deriv_beanMap_eqOn hz
  have h := taylorCoeffZero_of_bean_ode differentiable_id.differentiableOn
    differentiableOn_beanMap beanMap_zero hode
  have hid1 : taylorCoeffZero (id : ℂ → ℂ) 1 = 1 := by simp [taylorCoeffZero_one]
  have hid_ge2 : ∀ n : ℕ, 2 ≤ n → taylorCoeffZero (id : ℂ → ℂ) n = 0 := by
    intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    rw [taylorCoeffZero_def, iteratedDeriv_succ', deriv_id', iteratedDeriv_succ', deriv_const',
      show (fun _ : ℂ ↦ (0 : ℂ)) = 0 from rfl, iteratedDeriv_const_zero, zero_div]
  obtain ⟨h1, h2, h3, h4⟩ := h
  simp only [hid1, hid_ge2 2 (by omega), hid_ge2 3 (by omega), hid_ge2 4 (by omega)] at h1 h2 h3 h4
  exact ⟨h1, by rw [h2]; norm_num, by rw [h3]; norm_num, by rw [h4]; norm_num⟩

/-- First derivative of `beanMap` at `0`: $\mathfrak{B}'(0) = 1/2$. -/
theorem deriv_beanMap_zero : deriv beanMap 0 = 1 / 2 := by
  rw [← taylorCoeffZero_one]; exact taylorCoeffZero_beanMap_all.1

/-- Second derivative of `beanMap` at `0`: $\mathfrak{B}''(0) = -1/4$. -/
theorem iteratedDeriv_two_beanMap_zero : iteratedDeriv 2 beanMap 0 = -1 / 4 := by
  have h := taylorCoeffZero_beanMap_all.2.1
  rw [taylorCoeffZero_def] at h; norm_num [Nat.factorial] at h; linear_combination 2 * h

/-- Third derivative of `beanMap` at `0`: $\mathfrak{B}'''(0) = -5/8$. -/
theorem iteratedDeriv_three_beanMap_zero : iteratedDeriv 3 beanMap 0 = -5 / 8 := by
  have h := taylorCoeffZero_beanMap_all.2.2.1
  rw [taylorCoeffZero_def] at h; norm_num [Nat.factorial] at h; linear_combination 6 * h

/-- Fourth derivative of `beanMap` at `0`: $\mathfrak{B}^{(4)}(0) = 17/16$. -/
theorem iteratedDeriv_four_beanMap_zero : iteratedDeriv 4 beanMap 0 = 17 / 16 := by
  have h := taylorCoeffZero_beanMap_all.2.2.2
  rw [taylorCoeffZero_def] at h; norm_num [Nat.factorial] at h; linear_combination 24 * h

/-- Zeroth Taylor coefficient of `beanMap` at `0`. -/
theorem taylorCoeffZero_beanMap_zero : taylorCoeffZero beanMap 0 = 1 := by
  rw [taylorCoeffZero_zero, beanMap_zero]

/-- First Taylor coefficient of `beanMap` at `0`. -/
theorem taylorCoeffZero_beanMap_one : taylorCoeffZero beanMap 1 = 1 / 2 :=
  taylorCoeffZero_beanMap_all.1

/-- Second Taylor coefficient of `beanMap` at `0`. -/
theorem taylorCoeffZero_beanMap_two : taylorCoeffZero beanMap 2 = -1 / 8 :=
  taylorCoeffZero_beanMap_all.2.1

/-- Third Taylor coefficient of `beanMap` at `0`. -/
theorem taylorCoeffZero_beanMap_three : taylorCoeffZero beanMap 3 = -5 / 48 :=
  taylorCoeffZero_beanMap_all.2.2.1

/-- Fourth Taylor coefficient of `beanMap` at `0`. -/
theorem taylorCoeffZero_beanMap_four : taylorCoeffZero beanMap 4 = 17 / 384 :=
  taylorCoeffZero_beanMap_all.2.2.2

/-! ### The Class $\mathcal{BT}_{\mathfrak{B}}$ -/

/-- The class $\mathcal{BT}_{\mathfrak{B}}$ of bounded turning functions associated with the
bean-shaped domain: univalent normalized analytic functions `f` whose derivative is subordinate
to `beanMap`. -/
def IsBeanBoundedTurning (f : ℂ → ℂ) : Prop :=
  IsSchlicht f ∧ IsSubordinate (deriv f) beanMap

/-- Definitional characterization of `IsBeanBoundedTurning`. -/
theorem isBeanBoundedTurning_def {f : ℂ → ℂ} :
    IsBeanBoundedTurning f ↔ IsSchlicht f ∧ IsSubordinate (deriv f) beanMap := by
  rfl

/-- Simp characterization of `IsBeanBoundedTurning`. -/
@[simp]
theorem isBeanBoundedTurning_iff {f : ℂ → ℂ} :
    IsBeanBoundedTurning f ↔ IsSchlicht f ∧ IsSubordinate (deriv f) beanMap := by
  rfl

/-- Every function in $\mathcal{BT}_{\mathfrak{B}}$ is univalent (`IsSchlicht`). -/
theorem IsBeanBoundedTurning.isSchlicht {f : ℂ → ℂ} (hf : IsBeanBoundedTurning f) :
    IsSchlicht f :=
  hf.1

/-- Every function in $\mathcal{BT}_{\mathfrak{B}}$ is normalized analytic on the unit disc. -/
theorem IsBeanBoundedTurning.isNormalizedAnalytic {f : ℂ → ℂ} (hf : IsBeanBoundedTurning f) :
    IsNormalizedAnalytic f :=
  hf.1.isNormalizedAnalytic

/-- Every function in $\mathcal{BT}_{\mathfrak{B}}$ has derivative subordinate to `beanMap`. -/
theorem IsBeanBoundedTurning.isSubordinate_deriv {f : ℂ → ℂ} (hf : IsBeanBoundedTurning f) :
    IsSubordinate (deriv f) beanMap :=
  hf.2

/-- Characterization of $\mathcal{BT}_{\mathfrak{B}}$ using only normalized analyticity and
subordination of `deriv f` to `beanMap`: univalence follows automatically from the
Noshiro–Warschawski theorem since `Re (beanMap z) > 0`. -/
theorem isBeanBoundedTurning_iff_isNormalizedAnalytic {f : ℂ → ℂ} :
    IsBeanBoundedTurning f ↔ IsNormalizedAnalytic f ∧ IsSubordinate (deriv f) beanMap := by
  constructor
  · intro hf; exact ⟨hf.isNormalizedAnalytic, hf.isSubordinate_deriv⟩
  · rintro ⟨hfA, hsub⟩
    refine ⟨?_, hsub⟩
    have hNW : IsNoshiroWarschawski f := by
      rw [isNoshiroWarschawski_iff_deriv_re_pos]
      refine ⟨hfA, fun z hz ↦ ?_⟩
      obtain ⟨ω, hω, heq⟩ := isSubordinate_iff.mp hsub
      rw [heq hz, Function.comp_apply]
      exact re_beanMap_pos (hω.mapsTo hz)
    exact hNW.isSchlicht

/-- Every function in $\mathcal{BT}_{\mathfrak{B}}$ belongs to the Noshiro–Warschawski class. -/
theorem IsBeanBoundedTurning.isNoshiroWarschawski {f : ℂ → ℂ} (hf : IsBeanBoundedTurning f) :
    IsNoshiroWarschawski f := by
  rw [isNoshiroWarschawski_iff_deriv_re_pos]
  refine ⟨hf.isNormalizedAnalytic, fun z hz ↦ ?_⟩
  obtain ⟨ω, hω, heq⟩ := isSubordinate_iff.mp hf.isSubordinate_deriv
  rw [heq hz, Function.comp_apply]
  exact re_beanMap_pos (hω.mapsTo hz)

/-! ### Disc Primitive, Carathéodory Construction, and Extremal Functions -/

/-- The termwise primitive on the open unit disc vanishing at `0`:
`discPrimitive g z = ∑' n, (a_n / (n + 1)) * z^(n + 1)` where `a_n = taylorCoeffZero g n`. -/
noncomputable def discPrimitive (g : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∑' n : ℕ, (taylorCoeffZero g n / ((n + 1 : ℕ) : ℂ)) * z ^ (n + 1)

/-- Unapplied definitional equation for `discPrimitive`. -/
theorem discPrimitive_def (g : ℂ → ℂ) :
    discPrimitive g =
      fun z ↦ ∑' n : ℕ, (taylorCoeffZero g n / ((n + 1 : ℕ) : ℂ)) * z ^ (n + 1) := by
  rfl

/-- Pointwise evaluation formula for `discPrimitive`. -/
@[simp]
theorem discPrimitive_apply (g : ℂ → ℂ) (z : ℂ) :
    discPrimitive g z = ∑' n : ℕ, (taylorCoeffZero g n / ((n + 1 : ℕ) : ℂ)) * z ^ (n + 1) := by
  rfl

/-- The disc primitive vanishes at the origin. -/
theorem discPrimitive_zero (g : ℂ → ℂ) : discPrimitive g 0 = 0 := by
  simp [discPrimitive_apply, zero_pow (Nat.succ_ne_zero _)]

private noncomputable def discPrimitiveCoeffs (g : ℂ → ℂ) : ℕ → ℂ
  | 0 => 0
  | n + 1 => taylorCoeffZero g n / ((n + 1 : ℕ) : ℂ)

private lemma hasFPowerSeriesOnBall_discPrimitive {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball 0 1)) :
    HasFPowerSeriesOnBall (discPrimitive g)
      (FormalMultilinearSeries.ofScalars ℂ (discPrimitiveCoeffs g)) 0 1 := by
  have hrad_g : (1 : ℝ≥0∞) ≤ (FormalMultilinearSeries.ofScalars ℂ (taylorCoeffZero g)).radius :=
    (hasFPowerSeriesOnBall_taylorCoeffZero hg).r_le
  have hrad :
      (1 : ℝ≥0∞) ≤ (FormalMultilinearSeries.ofScalars ℂ (discPrimitiveCoeffs g)).radius := by
    refine ENNReal.le_of_forall_nnreal_lt fun ρ hρ ↦ ?_
    obtain ⟨C, -, hC⟩ :=
      (FormalMultilinearSeries.ofScalars ℂ (taylorCoeffZero g)).norm_mul_pow_le_of_lt_radius
        (hρ.trans_le hrad_g)
    have hρ1 : (ρ : ℝ) ≤ 1 := by exact_mod_cast hρ.le
    refine FormalMultilinearSeries.le_radius_of_bound _ C fun k ↦ ?_
    rw [FormalMultilinearSeries.ofScalars_norm]
    cases k with
    | zero =>
      have h0 := hC 0
      rw [FormalMultilinearSeries.ofScalars_norm] at h0
      simpa [discPrimitiveCoeffs] using (mul_nonneg (norm_nonneg _) (pow_nonneg ρ.2 0)).trans h0
    | succ n =>
      have hn := hC n
      rw [FormalMultilinearSeries.ofScalars_norm] at hn
      have hdiv : ‖taylorCoeffZero g n / ((n + 1 : ℕ) : ℂ)‖ ≤ ‖taylorCoeffZero g n‖ := by
        rw [norm_div, Complex.norm_natCast]
        exact div_le_self (norm_nonneg _) (by exact_mod_cast Nat.succ_pos n)
      calc ‖discPrimitiveCoeffs g (n + 1)‖ * (ρ : ℝ) ^ (n + 1)
          = ‖taylorCoeffZero g n / ((n + 1 : ℕ) : ℂ)‖ * ((ρ : ℝ) ^ n * (ρ : ℝ)) := by
            rw [discPrimitiveCoeffs, pow_succ]
        _ ≤ ‖taylorCoeffZero g n‖ * ((ρ : ℝ) ^ n * 1) := by gcongr
        _ = ‖taylorCoeffZero g n‖ * (ρ : ℝ) ^ n := by ring
        _ ≤ C := hn
  refine (((FormalMultilinearSeries.ofScalars ℂ (discPrimitiveCoeffs g)).hasFPowerSeriesOnBall
    (zero_lt_one.trans_le hrad)).mono zero_lt_one hrad).congr fun z _ ↦ ?_
  change FormalMultilinearSeries.ofScalarsSum (E := ℂ) (discPrimitiveCoeffs g) z =
    discPrimitive g z
  rw [FormalMultilinearSeries.ofScalars_sum_eq, discPrimitive_apply]
  have hshift :
      (∑' k : ℕ, discPrimitiveCoeffs g k * z ^ k) =
        ∑' n : ℕ, discPrimitiveCoeffs g (n + 1) * z ^ (n + 1) := by
    refine (Nat.succ_injective.tsum_eq fun k hk ↦ ?_).symm
    cases k with
    | zero => simp [Function.mem_support, discPrimitiveCoeffs] at hk
    | succ n => exact ⟨n, rfl⟩
  simpa [smul_eq_mul, discPrimitiveCoeffs] using hshift

/-- The disc primitive of a holomorphic function on the unit disc is holomorphic on the disc. -/
theorem differentiableOn_discPrimitive {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball 0 1)) :
    DifferentiableOn ℂ (discPrimitive g) (ball 0 1) := by
  have h := (hasFPowerSeriesOnBall_discPrimitive hg).analyticOnNhd.differentiableOn
  rwa [eball_zero_one_eq_ball] at h

/-- The derivative of `discPrimitive g` agrees with `g` on the open unit disc. -/
theorem deriv_discPrimitive_eqOn {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball 0 1)) :
    EqOn (deriv (discPrimitive g)) g (ball 0 1) := by
  intro z hz
  have hze : ‖z‖ₑ < (1 : ℝ≥0∞) := by
    rw [← ofReal_norm]
    exact ENNReal.ofReal_lt_one.mpr (mem_ball_zero_iff.mp hz)
  have hd := (hasFPowerSeriesOnBall_discPrimitive hg).iteratedDeriv_eq_tsum_descFactorial_mul_pow
    hze 1
  rw [iteratedDeriv_one] at hd
  rw [hd]
  have hshift :
      (∑' k : ℕ, (k.descFactorial 1 : ℂ) * discPrimitiveCoeffs g k * z ^ (k - 1)) =
        ∑' n : ℕ, taylorCoeffZero g n * z ^ n := by
    have h1 :
        (∑' k : ℕ, (k.descFactorial 1 : ℂ) * discPrimitiveCoeffs g k * z ^ (k - 1)) =
          ∑' n : ℕ, ((n + 1).descFactorial 1 : ℂ) * discPrimitiveCoeffs g (n + 1) * z ^ n := by
      refine (Nat.succ_injective.tsum_eq fun k hk ↦ ?_).symm
      cases k with
      | zero => simp [Function.mem_support, Nat.descFactorial_zero] at hk
      | succ n => exact ⟨n, rfl⟩
    rw [h1]
    congr 1 with n
    simp only [Nat.descFactorial_one, discPrimitiveCoeffs]
    have hne : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    field_simp [hne]
  rw [hshift]
  exact (hasSum_taylorCoeffZero_mul_pow hg hz).tsum_eq

/-- If `g` is holomorphic on the unit disc with `g 0 = 1`, then `discPrimitive g` is normalized
analytic on the unit disc. -/
theorem isNormalizedAnalytic_discPrimitive {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball 0 1))
    (hg0 : g 0 = 1) : IsNormalizedAnalytic (discPrimitive g) := by
  rw [isNormalizedAnalytic_iff]
  refine ⟨differentiableOn_discPrimitive hg, discPrimitive_zero g, ?_⟩
  rw [deriv_discPrimitive_eqOn hg (mem_ball_self one_pos), hg0]

/-- Taylor coefficients of `discPrimitive g` at `0`. -/
theorem taylorCoeffZero_discPrimitive_succ {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball 0 1))
    (n : ℕ) :
    taylorCoeffZero (discPrimitive g) (n + 1) = taylorCoeffZero g n / ((n + 1 : ℕ) : ℂ) := by
  have hsum : ∀ z ∈ ball (0 : ℂ) 1,
      HasSum (fun k : ℕ ↦ discPrimitiveCoeffs g k * z ^ k) (discPrimitive g z) := by
    intro z hz
    rw [← eball_zero_one_eq_ball] at hz
    have hs := (hasFPowerSeriesOnBall_discPrimitive hg).hasSum hz
    rw [zero_add] at hs
    exact hs.congr_fun fun k ↦ by
      rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
  exact taylorCoeffZero_eq_of_hasSum_on_ball hsum (n + 1)

/-- General identity relating Taylor coefficients of `f` and `deriv f` at `0`. -/
theorem taylorCoeffZero_succ_eq_deriv (f : ℂ → ℂ) (n : ℕ) :
    taylorCoeffZero f (n + 1) = taylorCoeffZero (deriv f) n / ((n + 1 : ℕ) : ℂ) := by
  rw [taylorCoeffZero_def, taylorCoeffZero_def, iteratedDeriv_succ', Nat.factorial_succ,
    Nat.cast_mul, div_div, mul_comm]

/-- Function in $\mathcal{BT}_{\mathfrak{B}}$ constructed from a normalized Carathéodory function
`p` via `f'(z) = beanMap (cayleySchwarzMap p z)`. -/
noncomputable def beanFromCaratheodory (p : ℂ → ℂ) : ℂ → ℂ :=
  discPrimitive (beanMap ∘ cayleySchwarzMap p)

/-- Unapplied definitional equation for `beanFromCaratheodory`. -/
theorem beanFromCaratheodory_def (p : ℂ → ℂ) :
    beanFromCaratheodory p = discPrimitive (beanMap ∘ cayleySchwarzMap p) := by
  rfl

/-- Pointwise evaluation formula for `beanFromCaratheodory`. -/
@[simp]
theorem beanFromCaratheodory_apply (p : ℂ → ℂ) (z : ℂ) :
    beanFromCaratheodory p z = discPrimitive (beanMap ∘ cayleySchwarzMap p) z := by
  rfl

private lemma isSchwarzMap_cayleySchwarzMap {p : ℂ → ℂ} (hp : IsNormalizedCaratheodory p) :
    IsSchwarzMap (cayleySchwarzMap p) := by
  obtain ⟨hdiff, h0, hle, _⟩ := hp.cayleySchwarzMap_spec
  rw [isSchwarzMap_iff]
  refine ⟨hdiff, fun z hz ↦ ?_, h0⟩
  rw [mem_ball_zero_iff] at hz ⊢
  exact (hle z (mem_ball_zero_iff.mpr hz)).trans_lt hz

private lemma differentiableOn_beanMap_comp_cayleySchwarzMap {p : ℂ → ℂ}
    (hp : IsNormalizedCaratheodory p) :
    DifferentiableOn ℂ (beanMap ∘ cayleySchwarzMap p) (ball 0 1) :=
  differentiableOn_beanMap.comp (isSchwarzMap_cayleySchwarzMap hp).differentiableOn
    (isSchwarzMap_cayleySchwarzMap hp).mapsTo

/-- Derivative of `beanFromCaratheodory p` on the unit disc. -/
theorem deriv_beanFromCaratheodory_eqOn {p : ℂ → ℂ} (hp : IsNormalizedCaratheodory p) :
    EqOn (deriv (beanFromCaratheodory p)) (beanMap ∘ cayleySchwarzMap p) (ball 0 1) :=
  deriv_discPrimitive_eqOn (differentiableOn_beanMap_comp_cayleySchwarzMap hp)

/-- For every normalized Carathéodory function `p`, `beanFromCaratheodory p` belongs to
$\mathcal{BT}_{\mathfrak{B}}$. -/
theorem isBeanBoundedTurning_beanFromCaratheodory {p : ℂ → ℂ} (hp : IsNormalizedCaratheodory p) :
    IsBeanBoundedTurning (beanFromCaratheodory p) := by
  rw [isBeanBoundedTurning_iff_isNormalizedAnalytic]
  have hω := isSchwarzMap_cayleySchwarzMap hp
  have hg := differentiableOn_beanMap_comp_cayleySchwarzMap hp
  have hg0 : (beanMap ∘ cayleySchwarzMap p) 0 = 1 := by
    rw [Function.comp_apply, hω.map_zero, beanMap_zero]
  refine ⟨isNormalizedAnalytic_discPrimitive hg hg0, ?_⟩
  rw [isSubordinate_iff]
  exact ⟨cayleySchwarzMap p, hω, deriv_beanFromCaratheodory_eqOn hp⟩

/-- The $n$-th extremal function $f_n \in \mathcal{BT}_{\mathfrak{B}}$ satisfying
$f_n'(z) = \mathfrak{B}(z^n)$ and $f_n(0) = 0$. -/
noncomputable def beanExtremal (n : ℕ) : ℂ → ℂ :=
  discPrimitive (fun z ↦ beanMap (z ^ n))

/-- Unapplied definitional equation for `beanExtremal`. -/
theorem beanExtremal_def (n : ℕ) :
    beanExtremal n = discPrimitive (fun z ↦ beanMap (z ^ n)) := by
  rfl

/-- Pointwise evaluation formula for `beanExtremal`. -/
@[simp]
theorem beanExtremal_apply (n : ℕ) (z : ℂ) :
    beanExtremal n z = discPrimitive (fun w ↦ beanMap (w ^ n)) z := by
  rfl

private lemma isSchwarzMap_pow {n : ℕ} (hn : 1 ≤ n) :
    IsSchwarzMap (fun z : ℂ ↦ z ^ n) := by
  rw [isSchwarzMap_iff]
  refine ⟨(differentiable_pow n).differentiableOn, fun z hz ↦ ?_, zero_pow (by omega)⟩
  rw [mem_ball_zero_iff] at hz ⊢
  rw [norm_pow]
  exact (pow_le_of_le_one (norm_nonneg z) hz.le (by omega)).trans_lt hz

/-- For every $n \ge 1$, the extremal function `beanExtremal n` belongs to
$\mathcal{BT}_{\mathfrak{B}}$. -/
theorem isBeanBoundedTurning_beanExtremal {n : ℕ} (hn : 1 ≤ n) :
    IsBeanBoundedTurning (beanExtremal n) := by
  rw [isBeanBoundedTurning_iff_isNormalizedAnalytic]
  have hω := isSchwarzMap_pow hn
  have hg : DifferentiableOn ℂ (fun z : ℂ ↦ beanMap (z ^ n)) (ball 0 1) :=
    differentiableOn_beanMap.comp hω.differentiableOn hω.mapsTo
  have hn0 : n ≠ 0 := by omega
  have hg0 : beanMap ((0 : ℂ) ^ n) = 1 := by rw [zero_pow hn0, beanMap_zero]
  refine ⟨isNormalizedAnalytic_discPrimitive hg hg0, ?_⟩
  rw [isSubordinate_iff]
  exact ⟨fun z ↦ z ^ n, hω, deriv_discPrimitive_eqOn hg⟩

/-- Closed-form Taylor coefficients of `beanExtremal n` for all $n \ge 1$. -/
theorem taylorCoeffZero_beanExtremal_succ {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    taylorCoeffZero (beanExtremal n) (m + 1) =
      (if n ∣ m then taylorCoeffZero beanMap (m / n) else 0) / ((m + 1 : ℕ) : ℂ) := by
  have hω := isSchwarzMap_pow hn
  have hg : DifferentiableOn ℂ (fun z : ℂ ↦ beanMap (z ^ n)) (ball 0 1) :=
    differentiableOn_beanMap.comp hω.differentiableOn hω.mapsTo
  rw [beanExtremal_def, taylorCoeffZero_discPrimitive_succ hg m]
  congr 1
  have hfps := (hasFPowerSeriesOnBall_taylorCoeffZero differentiableOn_beanMap).comp_pow_ofScalars
    le_rfl (by omega : 0 < n)
  have hsum : ∀ z ∈ ball (0 : ℂ) 1,
      HasSum (fun k : ℕ ↦ (if n ∣ k then taylorCoeffZero beanMap (k / n) else 0) * z ^ k)
        (beanMap (z ^ n)) := by
    intro z hz
    rw [← eball_zero_one_eq_ball] at hz
    have hs := hfps.hasSum hz
    rw [zero_add] at hs
    exact hs.congr_fun fun k ↦ by
      rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
  exact taylorCoeffZero_eq_of_hasSum_on_ball hsum m

/-- Exact Taylor coefficients $a_2, a_3, a_4, a_5$ of the extremal function `beanExtremal 1`. -/
theorem taylorCoeffZero_beanExtremal_one :
    taylorCoeffZero (beanExtremal 1) 2 = 1 / 4 ∧
      taylorCoeffZero (beanExtremal 1) 3 = -1 / 24 ∧
      taylorCoeffZero (beanExtremal 1) 4 = -5 / 192 ∧
      taylorCoeffZero (beanExtremal 1) 5 = 17 / 1920 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [taylorCoeffZero_beanExtremal_succ le_rfl 1]; simp [deriv_beanMap_zero]; norm_num
  · rw [taylorCoeffZero_beanExtremal_succ le_rfl 2]; simp [taylorCoeffZero_beanMap_two]; norm_num
  · rw [taylorCoeffZero_beanExtremal_succ le_rfl 3]; simp [taylorCoeffZero_beanMap_three]; norm_num
  · rw [taylorCoeffZero_beanExtremal_succ le_rfl 4]; simp [taylorCoeffZero_beanMap_four]; norm_num

/-- Exact Taylor coefficients $a_2, a_3, a_4, a_5$ of the extremal function `beanExtremal 2`. -/
theorem taylorCoeffZero_beanExtremal_two :
    taylorCoeffZero (beanExtremal 2) 2 = 0 ∧
      taylorCoeffZero (beanExtremal 2) 3 = 1 / 6 ∧
      taylorCoeffZero (beanExtremal 2) 4 = 0 ∧
      taylorCoeffZero (beanExtremal 2) 5 = -1 / 40 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [taylorCoeffZero_beanExtremal_succ (by omega) 1]; norm_num
  · rw [taylorCoeffZero_beanExtremal_succ (by omega) 2]; simp [deriv_beanMap_zero]; norm_num
  · rw [taylorCoeffZero_beanExtremal_succ (by omega) 3]; norm_num
  · rw [taylorCoeffZero_beanExtremal_succ (by omega) 4]
    simp [taylorCoeffZero_beanMap_two]; norm_num

/-- Exact Taylor coefficients $a_2, a_3, a_4, a_5$ of the extremal function `beanExtremal 3`. -/
theorem taylorCoeffZero_beanExtremal_three :
    taylorCoeffZero (beanExtremal 3) 2 = 0 ∧
      taylorCoeffZero (beanExtremal 3) 3 = 0 ∧
      taylorCoeffZero (beanExtremal 3) 4 = 1 / 8 ∧
      taylorCoeffZero (beanExtremal 3) 5 = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [taylorCoeffZero_beanExtremal_succ (by omega) 1]; norm_num
  · rw [taylorCoeffZero_beanExtremal_succ (by omega) 2]; norm_num
  · rw [taylorCoeffZero_beanExtremal_succ (by omega) 3]; simp [deriv_beanMap_zero]; norm_num
  · rw [taylorCoeffZero_beanExtremal_succ (by omega) 4]; norm_num

/-- Exact Taylor coefficients $a_2, a_3, a_4, a_5$ of the extremal function `beanExtremal 4`. -/
theorem taylorCoeffZero_beanExtremal_four :
    taylorCoeffZero (beanExtremal 4) 2 = 0 ∧
      taylorCoeffZero (beanExtremal 4) 3 = 0 ∧
      taylorCoeffZero (beanExtremal 4) 4 = 0 ∧
      taylorCoeffZero (beanExtremal 4) 5 = 1 / 10 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [taylorCoeffZero_beanExtremal_succ (by omega) 1]; norm_num
  · rw [taylorCoeffZero_beanExtremal_succ (by omega) 2]; norm_num
  · rw [taylorCoeffZero_beanExtremal_succ (by omega) 3]; norm_num
  · rw [taylorCoeffZero_beanExtremal_succ (by omega) 4]; simp [deriv_beanMap_zero]; norm_num

/-! ### Carathéodory Coefficient Bridge -/

private lemma taylorCoeffZero_cayleySchwarzMap {p : ℂ → ℂ} (hp : IsNormalizedCaratheodory p) :
    let ω := cayleySchwarzMap p
    let c := taylorCoeffZero p
    taylorCoeffZero ω 1 = c 1 / 2 ∧
      taylorCoeffZero ω 2 = c 2 / 2 - c 1 ^ 2 / 4 ∧
      taylorCoeffZero ω 3 = c 3 / 2 - c 1 * c 2 / 2 + c 1 ^ 3 / 8 ∧
      taylorCoeffZero ω 4 =
        c 4 / 2 - c 1 * c 3 / 2 - c 2 ^ 2 / 4 + 3 / 8 * c 1 ^ 2 * c 2 - c 1 ^ 4 / 16 := by
  intro ω c
  have hp_diff : DifferentiableOn ℂ p (ball 0 1) :=
    (isCaratheodoryOnDisc_iff.mp (isNormalizedCaratheodory_iff.mp hp).1).1
  have hp0 : p 0 = 1 := (isNormalizedCaratheodory_iff.mp hp).2
  have hω_s := isSchwarzMap_cayleySchwarzMap hp
  have hω0 : ω 0 = 0 := hω_s.map_zero
  have hprod : EqOn (fun z ↦ ω z * (p z + 1)) (fun z ↦ p z - 1) (ball 0 1) := by
    intro z hz
    have hre : 0 < (p z + 1).re := by
      rw [Complex.add_re, Complex.one_re]; linarith [hp.re_pos hz]
    have hne : p z + 1 ≠ 0 := fun h ↦ by
      rw [h, Complex.zero_re] at hre; exact lt_irrefl 0 hre
    simp only [ω, cayleySchwarzMap_apply]
    exact div_mul_cancel₀ _ hne
  have hω_cd : ContDiffAt ℂ (⊤ : WithTop ℕ∞) ω 0 :=
    contDiffAt_of_differentiableOn hω_s.differentiableOn
  have hp_cd : ContDiffAt ℂ (⊤ : WithTop ℕ∞) p 0 := contDiffAt_of_differentiableOn hp_diff
  have hp1_cd : ContDiffAt ℂ (⊤ : WithTop ℕ∞) (fun z ↦ p z + 1) 0 := hp_cd.add contDiffAt_const
  have hconst_zero : ∀ k : ℕ, 1 ≤ k → iteratedDeriv k (fun _ : ℂ ↦ (1 : ℂ)) 0 = 0 := by
    intro k hk
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    rw [iteratedDeriv_succ', deriv_const', show (fun _ : ℂ ↦ (0 : ℂ)) = 0 from rfl,
      iteratedDeriv_const_zero]
  have hderiv_add : ∀ k : ℕ, 1 ≤ k →
      iteratedDeriv k (fun z ↦ p z + 1) 0 = iteratedDeriv k p 0 := by
    intro k hk
    change iteratedDeriv k (p + fun _ ↦ (1 : ℂ)) 0 = iteratedDeriv k p 0
    rw [iteratedDeriv_add (hp_cd.of_le le_top) contDiffAt_const, hconst_zero k hk, add_zero]
  have hderiv_sub : ∀ k : ℕ, 1 ≤ k →
      iteratedDeriv k (fun z ↦ p z - 1) 0 = iteratedDeriv k p 0 := by
    intro k hk
    change iteratedDeriv k (p - fun _ ↦ (1 : ℂ)) 0 = iteratedDeriv k p 0
    rw [iteratedDeriv_sub (hp_cd.of_le le_top) contDiffAt_const, hconst_zero k hk, sub_zero]
  have hmul : ∀ n : ℕ, 1 ≤ n →
      ∑ i ∈ Finset.range (n + 1),
        (n.choose i : ℂ) * iteratedDeriv i ω 0 * iteratedDeriv (n - i) (fun z ↦ p z + 1) 0 =
        iteratedDeriv n p 0 := by
    intro n hn
    have h1 := iteratedDeriv_zero_of_eqOn hprod n
    rw [hderiv_sub n hn] at h1
    rw [← h1]
    exact (iteratedDeriv_mul (hω_cd.of_le le_top) (hp1_cd.of_le le_top)).symm
  have heq1 := hmul 1 (by omega)
  have heq2 := hmul 2 (by omega)
  have heq3 := hmul 3 (by omega)
  have heq4 := hmul 4 (by omega)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, Nat.sub_self,
    iteratedDeriv_zero, hω0, hderiv_add 1 (by omega), hderiv_add 2 (by omega),
    hderiv_add 3 (by omega), hderiv_add 4 (by omega)] at heq1 heq2 heq3 heq4
  rw [hp0] at heq1 heq2 heq3 heq4
  norm_num [Nat.choose] at heq1 heq2 heq3 heq4
  have e1 : deriv ω 0 = deriv p 0 / 2 := by linear_combination heq1 / 2
  have e2 : iteratedDeriv 2 ω 0 = iteratedDeriv 2 p 0 / 2 - deriv p 0 ^ 2 / 2 := by
    rw [e1] at heq2; linear_combination heq2 / 2
  have e3 : iteratedDeriv 3 ω 0 =
      iteratedDeriv 3 p 0 / 2 - 3 / 2 * deriv p 0 * iteratedDeriv 2 p 0 +
        3 / 4 * deriv p 0 ^ 3 := by
    rw [e1, e2] at heq3; linear_combination heq3 / 2
  have e4 : iteratedDeriv 4 ω 0 =
      iteratedDeriv 4 p 0 / 2 - 2 * deriv p 0 * iteratedDeriv 3 p 0 -
        3 / 2 * iteratedDeriv 2 p 0 ^ 2 + 9 / 2 * deriv p 0 ^ 2 * iteratedDeriv 2 p 0 -
        3 / 2 * deriv p 0 ^ 4 := by
    rw [e1, e2, e3] at heq4; linear_combination heq4 / 2
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [taylorCoeffZero_one, c]; exact e1
  · simp only [taylorCoeffZero_def, c, Nat.factorial]; rw [e2]; norm_num; ring
  · simp only [taylorCoeffZero_def, c, Nat.factorial]; rw [e3]; norm_num; ring
  · simp only [taylorCoeffZero_def, c, Nat.factorial]; rw [e4]; norm_num; ring

private lemma taylorCoeffZero_beanMap_comp_schwarz {ω : ℂ → ℂ} (hω : IsSchwarzMap ω) :
    let h := beanMap ∘ ω
    let w := taylorCoeffZero ω
    taylorCoeffZero h 1 = w 1 / 2 ∧
      taylorCoeffZero h 2 = w 2 / 2 - w 1 ^ 2 / 8 ∧
      taylorCoeffZero h 3 = w 3 / 2 - w 1 * w 2 / 4 - 5 / 48 * w 1 ^ 3 ∧
      taylorCoeffZero h 4 =
        w 4 / 2 - w 1 * w 3 / 4 - w 2 ^ 2 / 8 - 5 / 16 * w 1 ^ 2 * w 2 + 17 / 384 * w 1 ^ 4 := by
  have hh_diff : DifferentiableOn ℂ (beanMap ∘ ω) (ball 0 1) :=
    differentiableOn_beanMap.comp hω.differentiableOn hω.mapsTo
  have hh0 : (beanMap ∘ ω) 0 = 1 := by
    rw [Function.comp_apply, hω.map_zero, beanMap_zero]
  have hode : EqOn (deriv (beanMap ∘ ω))
      (fun z ↦ deriv ω z * ((beanMap ∘ ω) z - (beanMap ∘ ω) z ^ 3 / 2)) (ball 0 1) := by
    intro z hz
    have hdω : HasDerivAt ω (deriv ω z) z :=
      (hω.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have hdB_eq : deriv beanMap (ω z) = beanMap (ω z) - beanMap (ω z) ^ 3 / 2 :=
      deriv_beanMap_eqOn (hω.mapsTo hz)
    have hdB : HasDerivAt beanMap (beanMap (ω z) - beanMap (ω z) ^ 3 / 2) (ω z) := by
      rw [← hdB_eq]
      exact (differentiableOn_beanMap.differentiableAt
        (isOpen_ball.mem_nhds (hω.mapsTo hz))).hasDerivAt
    dsimp only
    rw [(hdB.comp z hdω).deriv, Function.comp_apply]
    ring
  exact taylorCoeffZero_of_bean_ode hω.differentiableOn hh_diff hh0 hode

/-- Exact first four Taylor coefficients of `beanMap ∘ cayleySchwarzMap p` in terms of the
Carathéodory coefficients $c_k = \mathrm{taylorCoeffZero}\ p\ k$. -/
theorem taylorCoeffZero_beanMap_comp_cayleySchwarzMap {p : ℂ → ℂ}
    (hp : IsNormalizedCaratheodory p) :
    let h := beanMap ∘ cayleySchwarzMap p
    let c := taylorCoeffZero p
    taylorCoeffZero h 1 = c 1 / 4 ∧
      taylorCoeffZero h 2 = c 2 / 4 - 5 / 32 * c 1 ^ 2 ∧
      taylorCoeffZero h 3 = c 3 / 4 - 5 / 16 * c 1 * c 2 + 31 / 384 * c 1 ^ 3 ∧
      taylorCoeffZero h 4 =
        c 4 / 4 - 5 / 16 * c 1 * c 3 - 5 / 32 * c 2 ^ 2 +
          31 / 128 * c 1 ^ 2 * c 2 - 199 / 6144 * c 1 ^ 4 := by
  intro h c
  obtain ⟨hω1, hω2, hω3, hω4⟩ := taylorCoeffZero_cayleySchwarzMap hp
  obtain ⟨hb1, hb2, hb3, hb4⟩ :=
    taylorCoeffZero_beanMap_comp_schwarz (isSchwarzMap_cayleySchwarzMap hp)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hb1, hω1]; ring
  · rw [hb2, hω1, hω2]; ring
  · rw [hb3, hω1, hω2, hω3]; ring
  · rw [hb4, hω1, hω2, hω3, hω4]; ring

/-- Exact Taylor coefficients $a_2, a_3, a_4, a_5$ of `beanFromCaratheodory p` in terms of
$c_k = \mathrm{taylorCoeffZero}\ p\ k$. -/
theorem taylorCoeffZero_beanFromCaratheodory {p : ℂ → ℂ} (hp : IsNormalizedCaratheodory p) :
    let f := beanFromCaratheodory p
    let c := taylorCoeffZero p
    taylorCoeffZero f 2 = c 1 / 8 ∧
      taylorCoeffZero f 3 = c 2 / 12 - 5 / 96 * c 1 ^ 2 ∧
      taylorCoeffZero f 4 = c 3 / 16 - 5 / 64 * c 1 * c 2 + 31 / 1536 * c 1 ^ 3 ∧
      taylorCoeffZero f 5 =
        c 4 / 20 - 1 / 16 * c 1 * c 3 - 1 / 32 * c 2 ^ 2 +
          31 / 640 * c 1 ^ 2 * c 2 - 199 / 30720 * c 1 ^ 4 := by
  intro f c
  have hg := differentiableOn_beanMap_comp_cayleySchwarzMap hp
  obtain ⟨hb1, hb2, hb3, hb4⟩ := taylorCoeffZero_beanMap_comp_cayleySchwarzMap hp
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show f = discPrimitive (beanMap ∘ cayleySchwarzMap p) from rfl,
      taylorCoeffZero_discPrimitive_succ hg 1, hb1]; dsimp only [c]; push_cast; ring
  · rw [show f = discPrimitive (beanMap ∘ cayleySchwarzMap p) from rfl,
      taylorCoeffZero_discPrimitive_succ hg 2, hb2]; dsimp only [c]; push_cast; ring
  · rw [show f = discPrimitive (beanMap ∘ cayleySchwarzMap p) from rfl,
      taylorCoeffZero_discPrimitive_succ hg 3, hb3]; dsimp only [c]; push_cast; ring
  · rw [show f = discPrimitive (beanMap ∘ cayleySchwarzMap p) from rfl,
      taylorCoeffZero_discPrimitive_succ hg 4, hb4]; dsimp only [c]; push_cast; ring

/-- Carathéodory coefficient representation for any function $f \in \mathcal{BT}_{\mathfrak{B}}$:
there exists a normalized Carathéodory function $p \in \mathcal{P}$ expressing $a_2, a_3, a_4, a_5$
in terms of $c_1, c_2, c_3, c_4$. -/
theorem IsBeanBoundedTurning.exists_isNormalizedCaratheodory_coeffs {f : ℂ → ℂ}
    (hf : IsBeanBoundedTurning f) :
    ∃ p : ℂ → ℂ, IsNormalizedCaratheodory p ∧
      let c := taylorCoeffZero p
      taylorCoeffZero f 2 = c 1 / 8 ∧
      taylorCoeffZero f 3 = c 2 / 12 - 5 / 96 * c 1 ^ 2 ∧
      taylorCoeffZero f 4 = c 3 / 16 - 5 / 64 * c 1 * c 2 + 31 / 1536 * c 1 ^ 3 ∧
      taylorCoeffZero f 5 =
        c 4 / 20 - 1 / 16 * c 1 * c 3 - 1 / 32 * c 2 ^ 2 +
          31 / 640 * c 1 ^ 2 * c 2 - 199 / 30720 * c 1 ^ 4 := by
  obtain ⟨ω, hω, heq⟩ := isSubordinate_iff.mp hf.isSubordinate_deriv
  let p : ℂ → ℂ := fun z ↦ (1 + ω z) / (1 - ω z)
  have hp : IsNormalizedCaratheodory p := by
    rw [isNormalizedCaratheodory_iff_exists_schwarz]
    exact ⟨ω, hω.differentiableOn, hω.map_zero, fun _ hz ↦ hω.norm_le_norm hz, fun _ _ ↦ rfl⟩
  have hω_eq : EqOn (cayleySchwarzMap p) ω (ball 0 1) := by
    intro z hz
    have hnorm : ‖ω z‖ < 1 := mem_ball_zero_iff.mp (hω.mapsTo hz)
    have h1 : 1 - ω z ≠ 0 := fun h ↦ by
      have : ω z = 1 := by linear_combination -h
      rw [this, norm_one] at hnorm; exact lt_irrefl 1 hnorm
    simp only [cayleySchwarzMap_apply, p]
    field_simp [h1]; ring
  have hderiv_eq : EqOn (deriv f) (beanMap ∘ cayleySchwarzMap p) (ball 0 1) := fun z hz ↦ by
    rw [heq hz, Function.comp_apply, Function.comp_apply, hω_eq hz]
  have htc : ∀ k : ℕ, taylorCoeffZero (deriv f) k =
      taylorCoeffZero (beanMap ∘ cayleySchwarzMap p) k := fun k ↦ by
    rw [taylorCoeffZero_def, taylorCoeffZero_def, iteratedDeriv_zero_of_eqOn hderiv_eq k]
  obtain ⟨hb1, hb2, hb3, hb4⟩ := taylorCoeffZero_beanMap_comp_cayleySchwarzMap hp
  refine ⟨p, hp, ?_, ?_, ?_, ?_⟩
  · rw [taylorCoeffZero_succ_eq_deriv f 1, htc 1, hb1]; push_cast; ring
  · rw [taylorCoeffZero_succ_eq_deriv f 2, htc 2, hb2]; push_cast; ring
  · rw [taylorCoeffZero_succ_eq_deriv f 3, htc 3, hb3]; push_cast; ring
  · rw [taylorCoeffZero_succ_eq_deriv f 4, htc 4, hb4]; push_cast; ring

/-! ### Rotation Invariance -/

/-- Rotation conjugation of a normalized function on the unit disc:
`(rotateFun u f) z = u⁻¹ * f (u * z)`. -/
noncomputable def rotateFun (u : ℂ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  u⁻¹ * f (u * z)

/-- Unapplied definitional equation for `rotateFun`. -/
theorem rotateFun_def (u : ℂ) (f : ℂ → ℂ) :
    rotateFun u f = fun z ↦ u⁻¹ * f (u * z) := by
  rfl

/-- Pointwise evaluation formula for `rotateFun`. -/
@[simp]
theorem rotateFun_apply (u : ℂ) (f : ℂ → ℂ) (z : ℂ) :
    rotateFun u f z = u⁻¹ * f (u * z) := by
  rfl

/-- The class $\mathcal{BT}_{\mathfrak{B}}$ is invariant under unimodular rotations
$z \mapsto u^{-1} f(u z)$ with $\|u\| = 1$. -/
theorem IsBeanBoundedTurning.rotateFun {f : ℂ → ℂ} (hf : IsBeanBoundedTurning f)
    {u : ℂ} (hu : ‖u‖ = 1) : IsBeanBoundedTurning (Papers.arxiv_2502_02898.rotateFun u f) := by
  have hu_ne : u ≠ 0 := fun h ↦ by rw [h, norm_zero] at hu; norm_num at hu
  have hmaps : MapsTo (fun z : ℂ ↦ u * z) (ball 0 1) (ball 0 1) := by
    intro z hz
    rw [mem_ball_zero_iff] at hz ⊢
    rw [norm_mul, hu, one_mul]; exact hz
  have hfA := hf.isNormalizedAnalytic
  have hdiff_rot : DifferentiableOn ℂ (Papers.arxiv_2502_02898.rotateFun u f) (ball 0 1) := by
    have hcomp : DifferentiableOn ℂ (fun z : ℂ ↦ f (u * z)) (ball 0 1) :=
      hfA.differentiableOn.comp ((differentiable_id.const_mul u).differentiableOn) hmaps
    simpa [rotateFun_def] using hcomp.const_mul u⁻¹
  have hderiv_rot :
      EqOn (deriv (Papers.arxiv_2502_02898.rotateFun u f))
        (fun z ↦ deriv f (u * z)) (ball 0 1) := by
    intro z hz
    have h1 : HasDerivAt (fun ζ : ℂ ↦ u * ζ) u z := by
      simpa using (hasDerivAt_id z).const_mul u
    have h2 : HasDerivAt f (deriv f (u * z)) (u * z) :=
      (hfA.differentiableOn.differentiableAt (isOpen_ball.mem_nhds (hmaps hz))).hasDerivAt
    have h3 : HasDerivAt (Papers.arxiv_2502_02898.rotateFun u f)
        (u⁻¹ * (deriv f (u * z) * u)) z :=
      (h2.comp z h1).const_mul u⁻¹
    rw [h3.deriv]; field_simp [hu_ne]
  rw [isBeanBoundedTurning_iff_isNormalizedAnalytic]
  refine ⟨?_, ?_⟩
  · rw [isNormalizedAnalytic_iff]
    refine ⟨hdiff_rot, ?_, ?_⟩
    · simp [rotateFun_apply, hfA.map_zero]
    · have h0 := hderiv_rot (mem_ball_self one_pos)
      dsimp only at h0
      rw [h0, mul_zero, hfA.deriv_zero]
  · obtain ⟨ω, hω, heq⟩ := isSubordinate_iff.mp hf.isSubordinate_deriv
    have hrot_s : IsSchwarzMap (fun z : ℂ ↦ u * z) := by
      rw [isSchwarzMap_iff]
      exact ⟨(differentiable_id.const_mul u).differentiableOn, hmaps, mul_zero u⟩
    rw [isSubordinate_iff]
    refine ⟨ω ∘ (fun z : ℂ ↦ u * z), hω.comp hrot_s, fun z hz ↦ ?_⟩
    have hz' := hderiv_rot hz
    dsimp only at hz'
    rw [hz', heq (hmaps hz)]
    rfl

/-- Effect of unimodular rotation on Taylor coefficients at `0`:
`taylorCoeffZero (rotateFun u f) n = u ^ (n - 1) * taylorCoeffZero f n` for $n \ge 1$. -/
theorem taylorCoeffZero_rotateFun {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1))
    {u : ℂ} (hu : ‖u‖ = 1) {n : ℕ} (hn : 1 ≤ n) :
    taylorCoeffZero (rotateFun u f) n = u ^ (n - 1) * taylorCoeffZero f n := by
  have hu_ne : u ≠ 0 := fun h ↦ by rw [h, norm_zero] at hu; norm_num at hu
  have hsum : ∀ z ∈ ball (0 : ℂ) 1,
      HasSum (fun k : ℕ ↦ (u⁻¹ * taylorCoeffZero f k * u ^ k) * z ^ k)
        (rotateFun u f z) := by
    intro z hz
    have huz : u * z ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff] at hz ⊢
      rw [norm_mul, hu, one_mul]; exact hz
    have hs := (hasSum_taylorCoeffZero_mul_pow hf huz).mul_left u⁻¹
    rw [rotateFun_apply]
    exact hs.congr_fun fun k ↦ by rw [mul_pow]; ring
  rw [taylorCoeffZero_eq_of_hasSum_on_ball hsum n]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel, pow_succ]
  field_simp [hu_ne]

end Papers.arxiv_2502_02898
