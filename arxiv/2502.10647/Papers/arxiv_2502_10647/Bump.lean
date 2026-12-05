module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan T. Barron, "A Power Transform",
   arXiv:2502.10647 (v1), https://arxiv.org/abs/2502.10647. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_10647.Defs
public import PaperLib.Analysis.Convolution.ChenMangasarian.CanonicalKernels
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Order.Compact

/-!
# Bump Functions for Barron's Power Transform (`arXiv:2502.10647v1`)

Formalizes Section 5 (Bump Functions) and the JAX bump expression in Section 9 of Jonathan T.
Barron's *A Power Transform* (`arXiv:2502.10647v1`) under standard Lean axioms.

## Main declarations

* `powerBump_eq_simpl`, `powerBump_eq_inv_form`, `powerBump_eq_powerUnnormDensity`: closed form,
  JAX reciprocal form, and unnormalized-density link.
* `support_powerBump`, `tsupport_powerBump`, `hasCompactSupport_powerBump`: compact support
  `[-1, 1]` and bounds (`powerBump_le_one`, `antitoneOn_powerBump_Ici`).
* `classicBump_eq_expNegInvGlue`, `contDiff_classicBump`, `powerBump_two_eq_classicBump`:
  relation to `expNegInvGlue` and `λ = 2`.
* `contDiff_powerBump`, `iteratedDeriv_powerBump_of_one_le`: `C^∞` smoothness for `1 < λ`.
* `tendsto_powerBump_one_right`, `tendsto_integral_powerBump_mul_div`,
  `tendsto_powerBump_atTop_epanechnikov`, `tendsto_integral_powerBump_atTop`: Dirac-delta
  (`λ → 1⁺`) and Epanechnikov (`λ → +∞`) limits.

## Source correspondence

* `main.tex` (`arXiv:2502.10647v1`): Section 5 (`sec:bump`,
  L246–281) and Section 9 (`sec:implementation`, L454–456).

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2502_10647

open Real Set Filter MeasureTheory
open scoped Topology ContDiff

/-! ### 1. Simplification and Unnormalized-Density Link -/

/-- Simplified closed form of `powerBump x lam` for `1 < lam`. -/
theorem powerBump_eq_simpl {lam : ℝ} (hlam : 1 < lam) (x : ℝ) :
    powerBump x lam =
      if |x| < 1 then Real.exp (lam * (1 - (1 - x ^ 2) ^ (1 / (1 - lam)))) else 0 := by
  rw [powerBump_def]; split_ifs with hx
  · rw [powerTransform_coe_pos_ne_one (by linarith) hlam.ne',
      show 1 + (1 - lam) / lam * (lam / (lam - 1) * x ^ 2) = 1 - x ^ 2 by
        field_simp [(by linarith : lam ≠ 0), sub_ne_zero.mpr hlam.ne']; ring]
    congr 1; ring
  · rfl

/-- Simplified closed form of `powerBump x lam` on `|x| < 1` for `1 < lam`. -/
theorem powerBump_of_lt_eq_simpl {lam x : ℝ} (hlam : 1 < lam) (hx : |x| < 1) :
    powerBump x lam = Real.exp (lam * (1 - (1 - x ^ 2) ^ (1 / (1 - lam)))) := by
  rw [powerBump_eq_simpl hlam, ite_eq_left_iff.mpr fun h ↦ absurd hx h]

/-- Equivalent reciprocal-parameter formula used in the paper's reference implementation. -/
theorem powerBump_eq_inv_form {lam : ℝ} (hlam : 1 < lam) (x : ℝ) :
    powerBump x lam =
      if |x| < 1 then Real.exp (-powerTransform ((1 / (1 - 1 / lam)) * x ^ 2) (lam : EReal))
      else 0 := by
  rw [powerBump_def, show lam / (lam - 1) = 1 / (1 - 1 / lam) by
    field_simp [(by linarith : lam ≠ 0), sub_ne_zero.mpr hlam.ne']]

/-- Link between `powerBump` and the unnormalized density `powerUnnormDensity` (`c ≠ 0`). -/
theorem powerBump_eq_powerUnnormDensity {lam c : ℝ} (hlam : 1 < lam) (hc : c ≠ 0) (x : ℝ) :
    powerBump x lam = powerUnnormDensity (c * √(2 * lam / (lam - 1)) * x) (lam : EReal) c := by
  have hpos : 0 < lam := by linarith
  have hsub : 0 < lam - 1 := sub_pos.mpr hlam
  have hquad : (2⁻¹ : ℝ) * ((c * √(2 * lam / (lam - 1)) * x) / c) ^ 2 =
      lam / (lam - 1) * x ^ 2 := by
    have hsq : (√(2 * lam / (lam - 1))) ^ 2 = 2 * lam / (lam - 1) := Real.sq_sqrt (by positivity)
    rw [show (c * √(2 * lam / (lam - 1)) * x) / c = √(2 * lam / (lam - 1)) * x by field_simp [hc],
      mul_pow, hsq]; ring
  have hdom : MemDomain ((2⁻¹ : ℝ) * ((c * √(2 * lam / (lam - 1)) * x) / c) ^ 2) (lam : EReal) ↔
      |x| < 1 := by
    rw [memDomain_coe_pos_ne_one hpos hlam.ne', hquad,
      show 1 + (1 - lam) / lam * (lam / (lam - 1) * x ^ 2) = 1 - x ^ 2 by
        field_simp [hpos.ne', hsub.ne']; ring, sub_pos, sq_lt_one_iff_abs_lt_one x]
  by_cases hx : |x| < 1
  · rw [powerBump_of_lt hx, powerUnnormDensity_of_mem (hdom.mpr hx), powerLoss_apply]
    simpa only [one_div] using
      congrArg (fun t ↦ Real.exp (-powerTransform t (lam : EReal))) hquad.symm
  · rw [powerBump_of_one_le (not_lt.mp hx), powerUnnormDensity_of_not_mem fun h ↦ hx (hdom.mp h)]

/-! ### 2. Basic Properties and Compact Support -/

/-- `powerBump` is everywhere nonnegative. -/
theorem powerBump_nonneg (x lam : ℝ) : 0 ≤ powerBump x lam := by
  rw [powerBump_def]; split_ifs; exacts [(Real.exp_pos _).le, le_rfl]

/-- `powerBump` is strictly positive on `(-1, 1)`. -/
theorem powerBump_pos_of_lt {x : ℝ} (hx : |x| < 1) (lam : ℝ) : 0 < powerBump x lam := by
  rw [powerBump_of_lt hx]; exact Real.exp_pos _

/-- `powerBump x lam` is positive if and only if `|x| < 1`. -/
@[simp]
theorem powerBump_pos_iff (x lam : ℝ) : 0 < powerBump x lam ↔ |x| < 1 := by
  refine ⟨fun h ↦ ?_, fun hx ↦ powerBump_pos_of_lt hx lam⟩
  by_contra hx; rw [powerBump_of_one_le (not_lt.mp hx)] at h; exact lt_irrefl 0 h

/-- `powerBump x lam` vanishes if and only if `1 ≤ |x|`. -/
@[simp]
theorem powerBump_eq_zero_iff (x lam : ℝ) : powerBump x lam = 0 ↔ 1 ≤ |x| := by
  rw [← not_lt]
  exact ⟨fun h hx ↦ (powerBump_pos_of_lt hx lam).ne' h,
    fun hx ↦ powerBump_of_one_le (not_lt.mp hx) lam⟩

/-- At `x = 0`, `powerBump 0 lam = 1`. -/
theorem powerBump_zero_left (lam : ℝ) : powerBump 0 lam = 1 := by
  rw [powerBump_of_lt (by norm_num : |(0 : ℝ)| < 1), sq, mul_zero, mul_zero]
  suffices powerTransform 0 (lam : EReal) = 0 by simp [this]
  rcases lt_trichotomy lam 0 with hl | rfl | hl
  · by_cases hl1 : lam = -1 <;> [subst hl1; skip] <;>
      simp [powerTransform_coe_neg_ne_neg_one,
        show ((-1 : ℝ) : EReal) = (-1 : EReal) from rfl, *]
  · simp
  · by_cases hl1 : lam = 1 <;> [subst hl1; skip] <;> simp [powerTransform_coe_pos_ne_one, *]

/-- `powerBump` is even in `x`. -/
theorem powerBump_even (x lam : ℝ) : powerBump (-x) lam = powerBump x lam := by
  simp [powerBump_def, abs_neg]

private lemma powerBump_abs (x lam : ℝ) : powerBump |x| lam = powerBump x lam := by
  rcases le_total 0 x with h | h <;> [rw [abs_of_nonneg h]; rw [abs_of_nonpos h, powerBump_even]]

/-- Upper bound `powerBump x lam ≤ 1` for `1 < lam`. -/
theorem powerBump_le_one {lam : ℝ} (hlam : 1 < lam) (x : ℝ) : powerBump x lam ≤ 1 := by
  by_cases hx : |x| < 1
  · rw [powerBump_of_lt_eq_simpl hlam hx, Real.exp_le_one_iff]
    have hrpow : 1 ≤ (1 - x ^ 2) ^ (1 / (1 - lam)) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos
        (sub_pos.mpr ((sq_lt_one_iff_abs_lt_one x).mpr hx)) (sub_le_self 1 (sq_nonneg x))
        (div_nonpos_of_nonneg_of_nonpos zero_le_one (by linarith))
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (sub_nonpos.mpr hrpow)
  · rw [powerBump_of_one_le (not_lt.mp hx)]; norm_num

/-- Strict inequality `powerBump x lam < 1` for `1 < lam` and `x ≠ 0`. -/
theorem powerBump_lt_one_of_ne_zero {lam x : ℝ} (hlam : 1 < lam) (hx : x ≠ 0) :
    powerBump x lam < 1 := by
  by_cases hlt : |x| < 1
  · rw [powerBump_of_lt_eq_simpl hlam hlt, Real.exp_lt_one_iff]
    have hrpow : 1 < (1 - x ^ 2) ^ (1 / (1 - lam)) :=
      Real.one_lt_rpow_of_pos_of_lt_one_of_neg
        (sub_pos.mpr ((sq_lt_one_iff_abs_lt_one x).mpr hlt))
        (sub_lt_self 1 (sq_pos_of_ne_zero hx))
        (div_neg_of_pos_of_neg zero_lt_one (sub_neg.mpr hlam))
    exact mul_neg_of_pos_of_neg (by linarith) (sub_neg.mpr hrpow)
  · rw [powerBump_of_one_le (not_lt.mp hlt)]; norm_num

/-- `x ↦ powerBump x lam` is antitone on `[0, ∞)` for `1 < lam`. -/
theorem antitoneOn_powerBump_Ici {lam : ℝ} (hlam : 1 < lam) :
    AntitoneOn (fun x ↦ powerBump x lam) (Ici 0) := by
  intro x hx y hy hxy; dsimp only
  by_cases hy1 : |y| < 1
  · have hx1 : |x| < 1 := by
      rw [abs_of_nonneg (mem_Ici.mp hx)]
      exact hxy.trans_lt (by rwa [abs_of_nonneg (mem_Ici.mp hy)] at hy1)
    rw [powerBump_of_lt_eq_simpl hlam hx1, powerBump_of_lt_eq_simpl hlam hy1, Real.exp_le_exp]
    have hsq : x ^ 2 ≤ y ^ 2 := sq_le_sq' (by linarith [mem_Ici.mp hx, mem_Ici.mp hy]) hxy
    have hrpow : (1 - x ^ 2) ^ (1 / (1 - lam)) ≤ (1 - y ^ 2) ^ (1 / (1 - lam)) :=
      Real.rpow_le_rpow_of_nonpos (sub_pos.mpr ((sq_lt_one_iff_abs_lt_one y).mpr hy1))
        (by linarith) (div_nonpos_of_nonneg_of_nonpos zero_le_one (by linarith))
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left hrpow 1) (by linarith)
  · rw [powerBump_of_one_le (not_lt.mp hy1)]; exact powerBump_nonneg x lam

/-- Open support of `x ↦ powerBump x lam` is `(-1, 1)`. -/
theorem support_powerBump (lam : ℝ) :
    Function.support (fun x ↦ powerBump x lam) = Ioo (-1 : ℝ) 1 := by
  ext x; simp only [Function.mem_support, ne_eq, powerBump_eq_zero_iff, not_le, mem_Ioo, abs_lt]

/-- Topological support of `x ↦ powerBump x lam` is `[-1, 1]`. -/
theorem tsupport_powerBump (lam : ℝ) :
    tsupport (fun x ↦ powerBump x lam) = Icc (-1 : ℝ) 1 := by
  rw [tsupport, support_powerBump, closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)]

/-- `x ↦ powerBump x lam` has compact support. -/
theorem hasCompactSupport_powerBump (lam : ℝ) :
    HasCompactSupport (fun x ↦ powerBump x lam) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-1 : ℝ)) (b := 1))
    (by rw [support_powerBump]; exact Ioo_subset_Icc_self)

/-! ### 3. Classic Bump Function Relation -/

/-- `classicBump` expressed via Mathlib's `expNegInvGlue`. -/
theorem classicBump_eq_expNegInvGlue (x : ℝ) :
    classicBump x = expNegInvGlue (1 - x ^ 2) := by
  rw [classicBump_def, expNegInvGlue]
  have hiff : |x| < 1 ↔ ¬ 1 - x ^ 2 ≤ 0 := by rw [not_le, sub_pos, sq_lt_one_iff_abs_lt_one x]
  by_cases hx : |x| < 1
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hx h, ite_eq_right_iff.mpr fun h ↦ absurd h (hiff.mp hx)]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx,
      ite_eq_left_iff.mpr fun h ↦ absurd (hiff.mpr h) hx]

/-- `classicBump` is everywhere nonnegative. -/
theorem classicBump_nonneg (x : ℝ) : 0 ≤ classicBump x := by
  rw [classicBump_eq_expNegInvGlue]; exact expNegInvGlue.nonneg _

/-- `classicBump` is even. -/
theorem classicBump_even (x : ℝ) : classicBump (-x) = classicBump x := by
  simp [classicBump_def, abs_neg]

/-- Open support of `classicBump` is `(-1, 1)`. -/
theorem support_classicBump : Function.support classicBump = Ioo (-1 : ℝ) 1 := by
  ext x; simp only [Function.mem_support, ne_eq, classicBump_eq_expNegInvGlue,
    expNegInvGlue.zero_iff_nonpos, not_le, sub_pos, sq_lt_one_iff_abs_lt_one, mem_Ioo, abs_lt]

/-- Topological support of `classicBump` is `[-1, 1]`. -/
theorem tsupport_classicBump : tsupport classicBump = Icc (-1 : ℝ) 1 := by
  rw [tsupport, support_classicBump, closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)]

/-- `classicBump` has compact support. -/
theorem hasCompactSupport_classicBump : HasCompactSupport classicBump :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-1 : ℝ)) (b := 1))
    (by rw [support_classicBump]; exact Ioo_subset_Icc_self)

/-- `classicBump` is `C^∞` on `ℝ`. -/
theorem contDiff_classicBump : ContDiff ℝ ∞ classicBump := by
  rw [show classicBump = fun x : ℝ ↦ expNegInvGlue (1 - x ^ 2) from
    funext classicBump_eq_expNegInvGlue]
  exact (expNegInvGlue.contDiff (n := ⊤)).comp (contDiff_const.sub (contDiff_id.pow 2))

/-- Relation `b(x, 2) = (e * b_classic x)^2` for all `x : ℝ` (Section 5). -/
theorem powerBump_two_eq_classicBump (x : ℝ) :
    powerBump x 2 = (Real.exp 1 * classicBump x) ^ 2 := by
  by_cases hx : |x| < 1
  · rw [powerBump_of_lt_eq_simpl (by norm_num : (1 : ℝ) < 2) hx, classicBump_of_lt hx,
      show (1 : ℝ) / (1 - 2) = -1 by norm_num, Real.rpow_neg_one, mul_pow,
      ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
    push_cast; congr 1; ring
  · rw [powerBump_of_one_le (not_lt.mp hx), classicBump_of_one_le (not_lt.mp hx)]; ring

/-! ### 4. Smoothness (`C^∞`) of `powerBump` for all `1 < λ` -/

private def bumpGlue (β c u : ℝ) : ℝ := if u ≤ 0 then 0 else Real.exp (-c * u ^ (-β))

private lemma bumpGlue_of_nonpos {β c u : ℝ} (hu : u ≤ 0) : bumpGlue β c u = 0 := by
  simp [bumpGlue, hu]

private lemma bumpGlue_of_pos {β c u : ℝ} (hu : 0 < u) :
    bumpGlue β c u = Real.exp (-c * u ^ (-β)) := by simp [bumpGlue, not_le.mpr hu]

private lemma powerBump_eq_exp_mul_bumpGlue {lam : ℝ} (hlam : 1 < lam) (x : ℝ) :
    powerBump x lam = Real.exp lam * bumpGlue (1 / (lam - 1)) lam (1 - x ^ 2) := by
  by_cases hx : |x| < 1
  · rw [powerBump_of_lt_eq_simpl hlam hx,
      bumpGlue_of_pos (sub_pos.mpr ((sq_lt_one_iff_abs_lt_one x).mpr hx)), ← Real.exp_add,
      show -(1 / (lam - 1)) = 1 / (1 - lam) by rw [one_div, one_div, ← inv_neg, neg_sub]]
    congr 1; ring
  · have hle : 1 ≤ x ^ 2 := (one_le_sq_iff_one_le_abs x).mpr (not_lt.mp hx)
    rw [powerBump_of_one_le (not_lt.mp hx), bumpGlue_of_nonpos (by linarith), mul_zero]

private def evalXY (t s : ℝ) : Polynomial (Polynomial ℝ) →+* ℝ :=
  Polynomial.eval₂RingHom (Polynomial.evalRingHom t) s

@[simp] private lemma evalXY_C (t s : ℝ) (p : Polynomial ℝ) :
    evalXY t s (Polynomial.C p) = p.eval t := by simp [evalXY]

@[simp] private lemma evalXY_X (t s : ℝ) : evalXY t s Polynomial.X = s := by simp [evalXY]

@[simp] private lemma evalXY_monomial (t s : ℝ) (k : ℕ) (p : Polynomial ℝ) :
    evalXY t s (Polynomial.monomial k p) = p.eval t * s ^ k := by
  simp [evalXY, Polynomial.eval₂_monomial]

private def mapDerivXY (P : Polynomial (Polynomial ℝ)) : Polynomial (Polynomial ℝ) :=
  P.sum fun k p ↦ Polynomial.monomial k (Polynomial.derivative p)

private lemma mapDerivXY_add (P Q : Polynomial (Polynomial ℝ)) :
    mapDerivXY (P + Q) = mapDerivXY P + mapDerivXY Q :=
  Polynomial.sum_add_index _ _ _ (fun _ ↦ by simp) (fun _ _ _ ↦ by simp [map_add])

private lemma mapDerivXY_monomial (k : ℕ) (p : Polynomial ℝ) :
    mapDerivXY (Polynomial.monomial k p) = Polynomial.monomial k (Polynomial.derivative p) :=
  Polynomial.sum_monomial_index _ _ (by simp)

private def derivOpXY (β c : ℝ) (P : Polynomial (Polynomial ℝ)) : Polynomial (Polynomial ℝ) :=
  -Polynomial.C ((Polynomial.X : Polynomial ℝ) ^ 2) * mapDerivXY P -
    Polynomial.C (β • (Polynomial.X : Polynomial ℝ)) * (Polynomial.X * P.derivative) +
    Polynomial.C ((c * β) • (Polynomial.X : Polynomial ℝ)) * Polynomial.X * P

private lemma tendsto_monomial_mul_bumpGlue {β c : ℝ} (hβ : 0 < β) (hc : 0 < c)
    (k m : ℕ) (a : ℝ) :
    Tendsto (fun u : ℝ ↦ a * (u⁻¹) ^ m * (u ^ (-β)) ^ k * bumpGlue β c u) (𝓝 0) (𝓝 0) := by
  have hlim0 :
      Tendsto (fun y : ℝ ↦ a * (y ^ ((m : ℝ) / β + k) * Real.exp (-c * y))) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      tendsto_const_nhds.mul (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((m : ℝ) / β + k) c hc)
  have hpos :
      Tendsto (fun u : ℝ ↦ a * (u⁻¹) ^ m * (u ^ (-β)) ^ k * bumpGlue β c u) (𝓝[>] 0) (𝓝 0) := by
    refine (hlim0.comp (tendsto_rpow_neg_nhdsGT_zero (neg_lt_zero.mpr hβ))).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    have h1 : u⁻¹ = (u ^ (-β)) ^ (1 / β) := by
      rw [← Real.rpow_mul hu.le, show -β * (1 / β) = -1 by field_simp [hβ.ne'], Real.rpow_neg_one]
    have hpow : (u⁻¹) ^ m = (u ^ (-β)) ^ ((m : ℝ) / β) := by
      rw [h1, ← Real.rpow_natCast, ← Real.rpow_mul (Real.rpow_nonneg hu.le _)]; congr 1; ring
    rw [bumpGlue_of_pos hu, hpow, ← Real.rpow_natCast (u ^ (-β)) k]
    dsimp only [Function.comp_def]; rw [Real.rpow_add (Real.rpow_pos_of_pos hu _)]; ring
  have hnonpos :
      Tendsto (fun u : ℝ ↦ a * (u⁻¹) ^ m * (u ^ (-β)) ^ k * bumpGlue β c u) (𝓝[≤] 0) (𝓝 0) :=
    tendsto_const_nhds.congr' (eventuallyEq_of_mem self_mem_nhdsWithin fun u hu ↦
      by rw [bumpGlue_of_nonpos hu, mul_zero])
  nth_rw 1 [← nhdsLE_sup_nhdsGT (0 : ℝ)]; exact tendsto_sup.mpr ⟨hnonpos, hpos⟩

private lemma tendsto_evalXY_mul_bumpGlue {β c : ℝ} (hβ : 0 < β) (hc : 0 < c)
    (P : Polynomial (Polynomial ℝ)) :
    Tendsto (fun u : ℝ ↦ evalXY u⁻¹ (u ^ (-β)) P * bumpGlue β c u) (𝓝 0) (𝓝 0) := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => simpa only [map_add, add_mul, add_zero] using hP.add hQ
  | monomial k p =>
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      simpa only [evalXY_monomial, Polynomial.eval_add, add_mul, add_zero] using hp.add hq
    | monomial m a =>
      simpa only [evalXY_monomial, Polynomial.eval_monomial] using
        tendsto_monomial_mul_bumpGlue hβ hc k m a

private lemma hasDerivAt_evalXY_of_pos (β : ℝ) {u : ℝ} (hu : 0 < u)
    (P : Polynomial (Polynomial ℝ)) :
    HasDerivAt (fun x ↦ evalXY x⁻¹ (x ^ (-β)) P)
      (evalXY u⁻¹ (u ^ (-β))
        (-Polynomial.C ((Polynomial.X : Polynomial ℝ) ^ 2) * mapDerivXY P -
          Polynomial.C (β • (Polynomial.X : Polynomial ℝ)) * (Polynomial.X * P.derivative)))
      u := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    refine ((hP.add hQ).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by simp)).congr_deriv ?_
    rw [mapDerivXY_add, Polynomial.derivative_add, mul_add, mul_add]; simp; ring
  | monomial k p =>
    have hp := (p.hasDerivAt u⁻¹).comp u (hasDerivAt_inv hu.ne')
    have hs : HasDerivAt (fun x ↦ (x ^ (-β)) ^ k) ((-(k : ℝ) * β) * u⁻¹ * (u ^ (-β)) ^ k) u := by
      have heq : (fun x : ℝ ↦ (x ^ (-β)) ^ k) =ᶠ[𝓝 u] fun x ↦ x ^ (-(k : ℝ) * β) := by
        filter_upwards [lt_mem_nhds hu] with x hx
        rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le, show (-β) * (k : ℝ) = -(k : ℝ) * β by ring]
      refine ((Real.hasDerivAt_rpow_const (Or.inl hu.ne') :
        HasDerivAt (fun x : ℝ ↦ x ^ (-(k : ℝ) * β)) _ u).congr_of_eventuallyEq heq).congr_deriv ?_
      rw [Real.rpow_sub hu, Real.rpow_one, ← Real.rpow_natCast (u ^ (-β)) k,
        ← Real.rpow_mul hu.le, show (-β) * (k : ℝ) = -(k : ℝ) * β by ring]; ring
    refine ((hp.mul hs).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by simp)).congr_deriv ?_
    rw [mapDerivXY_monomial, Polynomial.derivative_monomial, show
      Polynomial.X * Polynomial.monomial (k - 1) (p * (k : Polynomial ℝ)) =
        Polynomial.monomial k (p * (k : Polynomial ℝ)) by
      cases k <;> simp [Polynomial.X_mul_monomial]]
    simp only [Function.comp_apply, map_sub, map_mul, map_neg, evalXY_C, evalXY_monomial,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_smul, Polynomial.eval_mul,
      Polynomial.eval_natCast, smul_eq_mul]
    rw [show -(u ^ 2)⁻¹ = -((u⁻¹) ^ 2) by ring]; ring

private lemma hasDerivAt_evalXY_mul_bumpGlue {β c : ℝ} (hβ : 0 < β) (hc : 0 < c)
    (P : Polynomial (Polynomial ℝ)) (u : ℝ) :
    HasDerivAt (fun x ↦ evalXY x⁻¹ (x ^ (-β)) P * bumpGlue β c x)
      (evalXY u⁻¹ (u ^ (-β)) (derivOpXY β c P) * bumpGlue β c u) u := by
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · refine (hasDerivAt_const u 0).congr_of_eventuallyEq ?_ |>.congr_deriv ?_
    · filter_upwards [gt_mem_nhds hu] with x hx; rw [bumpGlue_of_nonpos hx.le, mul_zero]
    · rw [bumpGlue_of_nonpos hu.le, mul_zero]
  · rw [bumpGlue_of_nonpos (le_rfl : (0 : ℝ) ≤ 0), mul_zero, hasDerivAt_iff_tendsto_slope]
    refine ((tendsto_evalXY_mul_bumpGlue hβ hc (Polynomial.C Polynomial.X * P)).mono_left
      inf_le_left).congr fun x ↦ ?_
    simp only [slope_def_field, bumpGlue_of_nonpos (le_rfl : (0 : ℝ) ≤ 0), mul_zero, sub_zero,
      map_mul, evalXY_C, Polynomial.eval_X]; ring
  · have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (-c * x ^ (-β)))
        (c * β * u⁻¹ * u ^ (-β) * Real.exp (-c * u ^ (-β))) u :=
      (((Real.hasDerivAt_rpow_const (Or.inl hu.ne') :
        HasDerivAt (fun x : ℝ ↦ x ^ (-β)) _ u).const_mul (-c)).exp).congr_deriv
        (by rw [Real.rpow_sub hu, Real.rpow_one]; ring)
    refine (((hasDerivAt_evalXY_of_pos β hu P).mul hexp).congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [lt_mem_nhds hu] with x hx; simp [bumpGlue_of_pos hx]
    · rw [bumpGlue_of_pos hu, derivOpXY]
      simp only [map_add, map_sub, map_mul, map_neg, evalXY_C, evalXY_X,
        Polynomial.eval_smul, Polynomial.eval_X, smul_eq_mul]; ring

private lemma contDiff_evalXY_mul_bumpGlue {β c : ℝ} (hβ : 0 < β) (hc : 0 < c) {n : ℕ∞}
    (P : Polynomial (Polynomial ℝ)) :
    ContDiff ℝ n (fun x ↦ evalXY x⁻¹ (x ^ (-β)) P * bumpGlue β c x) := by
  apply contDiff_all_iff_nat.2 (fun m ↦ ?_) n
  induction m generalizing P with
  | zero =>
    exact contDiff_zero.2 <| continuous_iff_continuousAt.2 fun x ↦
      (hasDerivAt_evalXY_mul_bumpGlue hβ hc P x).continuousAt
  | succ m ihm =>
    rw [show ((m + 1 : ℕ) : WithTop ℕ∞) = m + 1 from rfl]
    refine contDiff_succ_iff_deriv.2 ⟨fun x ↦
      (hasDerivAt_evalXY_mul_bumpGlue hβ hc P x).differentiableAt, by simp, ?_⟩
    convert! ihm (derivOpXY β c P) using 2
    exact (hasDerivAt_evalXY_mul_bumpGlue hβ hc P _).deriv

private lemma contDiff_bumpGlue {β c : ℝ} (hβ : 0 < β) (hc : 0 < c) :
    ContDiff ℝ ∞ (bumpGlue β c) := by
  simpa [evalXY] using
    (contDiff_evalXY_mul_bumpGlue hβ hc (1 : Polynomial (Polynomial ℝ)) (n := ⊤))

/-- `x ↦ powerBump x lam` is `C^∞` on `ℝ` for every `1 < lam`. -/
theorem contDiff_powerBump {lam : ℝ} (hlam : 1 < lam) :
    ContDiff ℝ ∞ (fun x ↦ powerBump x lam) := by
  rw [show (fun x ↦ powerBump x lam) =
      fun x ↦ Real.exp lam * bumpGlue (1 / (lam - 1)) lam (1 - x ^ 2)
    from funext (powerBump_eq_exp_mul_bumpGlue hlam)]
  exact contDiff_const.mul ((contDiff_bumpGlue (div_pos zero_lt_one (sub_pos.mpr hlam))
    (by linarith)).comp (contDiff_const.sub (contDiff_id.pow 2)))

/-- `x ↦ powerBump x lam` is continuous on `ℝ` for every `1 < lam`. -/
theorem continuous_powerBump {lam : ℝ} (hlam : 1 < lam) :
    Continuous (fun x ↦ powerBump x lam) :=
  (contDiff_powerBump hlam).continuous

/-- Every derivative of `x ↦ powerBump x lam` vanishes on `{x | 1 ≤ |x|}` for `1 < lam`. -/
theorem iteratedDeriv_powerBump_of_one_le {lam x : ℝ} (hlam : 1 < lam) (hx : 1 ≤ |x|) (n : ℕ) :
    iteratedDeriv n (fun y ↦ powerBump y lam) x = 0 := by
  have hcont : Continuous (iteratedDeriv n (fun y ↦ powerBump y lam)) :=
    (contDiff_powerBump hlam).continuous_iteratedDeriv n (WithTop.coe_le_coe.mpr le_top)
  have hvanish : ∀ y : ℝ, 1 < |y| → iteratedDeriv n (fun z ↦ powerBump z lam) y = 0 := fun y hy ↦ by
    have heq : (fun z ↦ powerBump z lam) =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) := by
      filter_upwards [(isOpen_lt (continuous_const : Continuous fun _ : ℝ ↦ (1 : ℝ))
        continuous_abs).mem_nhds hy] with z hz
      exact powerBump_of_one_le hz.le lam
    rw [heq.iteratedDeriv_eq n]; simp
  have hcl : ∀ s : Set ℝ, x ∈ closure s → (∀ y ∈ s, 1 < |y|) →
      iteratedDeriv n (fun y ↦ powerBump y lam) x = 0 := fun s hs hsub ↦
    tendsto_nhds_unique' (mem_closure_iff_nhdsWithin_neBot.mp hs)
      hcont.continuousAt.continuousWithinAt.tendsto
      (tendsto_const_nhds.congr' (eventuallyEq_of_mem self_mem_nhdsWithin fun y hy ↦
        (hvanish y (hsub y hy)).symm))
  rcases le_abs.mp hx with hx1 | hxm1
  · exact hcl (Ioi 1) (by rw [closure_Ioi]; exact hx1)
      fun y hy ↦ lt_of_lt_of_le hy (le_abs_self y)
  · exact hcl (Iio (-1)) (by rw [closure_Iio]; exact le_neg.mp hxm1) fun y hy ↦ by
      have hy' : y < -1 := mem_Iio.mp hy; rw [abs_of_neg (by linarith)]; linarith

/-! ### 5. Dirac-Delta (`λ → 1⁺`) and Epanechnikov (`λ → +∞`) Limits -/

private lemma one_le_abs_of_not_mem_Icc {x : ℝ} (hx : x ∉ Icc (-1 : ℝ) 1) : 1 ≤ |x| := by
  by_contra h; exact hx (abs_le.mp (not_le.mp h).le)

private lemma powerBump_mul_eq_indicator (f : ℝ → ℝ) (lam : ℝ) :
    (fun x ↦ powerBump x lam * f x) =
      (Icc (-1 : ℝ) 1).indicator (fun x ↦ powerBump x lam * f x) := by
  ext x; by_cases hx : x ∈ Icc (-1 : ℝ) 1 <;> simp [hx, one_le_abs_of_not_mem_Icc]

private lemma powerBump_le_of_abs_le {lam x y : ℝ} (hlam : 1 < lam) (hxy : |x| ≤ |y|) :
    powerBump y lam ≤ powerBump x lam := by
  rw [← powerBump_abs x lam, ← powerBump_abs y lam]
  exact antitoneOn_powerBump_Ici hlam (abs_nonneg x) (abs_nonneg y) hxy

private lemma tendsto_one_sub_nhdsGT_one : Tendsto (fun lam : ℝ ↦ 1 - lam) (𝓝[>] 1) (𝓝[<] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨sub_self (1 : ℝ) ▸ ((tendsto_const_nhds (x := (1 : ℝ))).sub
    tendsto_id).mono_left (nhdsWithin_le_nhds (a := (1 : ℝ)) (s := Ioi 1)),
    eventually_mem_nhdsWithin.mono fun _ h ↦ sub_neg.mpr h⟩

private lemma tendsto_sub_one_nhdsGT_one : Tendsto (fun lam : ℝ ↦ lam - 1) (𝓝[>] 1) (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨sub_self (1 : ℝ) ▸ (tendsto_id.sub
    (tendsto_const_nhds (x := (1 : ℝ)))).mono_left (nhdsWithin_le_nhds (a := (1 : ℝ)) (s := Ioi 1)),
    eventually_mem_nhdsWithin.mono fun _ h ↦ sub_pos.mpr h⟩

private lemma tendsto_mul_atBot_nhdsGT_one {g : ℝ → ℝ} (hg : Tendsto g (𝓝[>] 1) atBot) :
    Tendsto (fun lam : ℝ ↦ lam * g lam) (𝓝[>] 1) atBot :=
  tendsto_atBot_mono' (𝓝[>] 1) (by
    filter_upwards [self_mem_nhdsWithin, hg.eventually_le_atBot 0] with lam hlam _
    nlinarith [mem_Ioi.mp hlam]) hg

/-- Pointwise limit as `λ → 1⁺`: `b(x, λ) → 1` at `x = 0` and `0` for `x ≠ 0` (Section 5). -/
theorem tendsto_powerBump_one_right (x : ℝ) :
    Tendsto (fun lam ↦ powerBump x lam) (𝓝[>] 1) (𝓝 (if x = 0 then 1 else 0)) := by
  by_cases hx0 : x = 0
  · subst hx0; simp only [↓reduceIte, powerBump_zero_left, tendsto_const_nhds]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx0]
    by_cases hx1 : |x| < 1
    · have hrpow := (tendsto_rpow_atBot_of_base_lt_one (1 - x ^ 2)
        (sub_pos.mpr ((sq_lt_one_iff_abs_lt_one x).mpr hx1))
        (sub_lt_self 1 (sq_pos_of_ne_zero hx0))).comp
        (by simpa only [one_div] using tendsto_inv_nhdsLT_zero.comp tendsto_one_sub_nhdsGT_one)
      have hsub : Tendsto (fun lam : ℝ ↦ 1 - (1 - x ^ 2) ^ (1 / (1 - lam))) (𝓝[>] 1) atBot := by
        simpa only [one_div, sub_eq_add_neg, Function.comp_def] using
          tendsto_atBot_add_const_left _ (1 : ℝ) (tendsto_neg_atTop_atBot.comp hrpow)
      exact (Real.tendsto_exp_atBot.comp (tendsto_mul_atBot_nhdsGT_one hsub)).congr'
        (eventually_mem_nhdsWithin.mono fun lam hlam ↦ (powerBump_of_lt_eq_simpl hlam hx1).symm)
    · exact tendsto_const_nhds.congr'
        (Eventually.of_forall fun lam ↦ (powerBump_of_one_le (not_lt.mp hx1) lam).symm)

/-- `x ↦ powerBump x lam` is integrable on `ℝ` for `1 < lam`. -/
theorem integrable_powerBump {lam : ℝ} (hlam : 1 < lam) :
    Integrable (fun x ↦ powerBump x lam) :=
  (continuous_powerBump hlam).integrable_of_hasCompactSupport (hasCompactSupport_powerBump lam)

/-- The integral `∫ x, powerBump x lam` is strictly positive for `1 < lam`. -/
theorem integral_powerBump_pos {lam : ℝ} (hlam : 1 < lam) : 0 < ∫ x, powerBump x lam :=
  MeasureTheory.integral_pos_of_integrable_nonneg_ne_zero (x := (0 : ℝ))
    (continuous_powerBump hlam) (integrable_powerBump hlam) (fun x ↦ powerBump_nonneg x lam)
    (by rw [powerBump_zero_left]; exact one_ne_zero)

private lemma tendsto_powerBump_ratio_one_right {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    Tendsto (fun lam ↦ powerBump δ lam / powerBump (δ / 2) lam) (𝓝[>] 1) (𝓝 0) := by
  let a : ℝ := 1 - δ ^ 2; let b : ℝ := 1 - (δ / 2) ^ 2
  have ha0 : 0 < a := by dsimp only [a]; nlinarith
  have hab : a < b := by dsimp only [a, b]; nlinarith
  have hb1 : b < 1 := by dsimp only [b]; nlinarith
  let u : ℝ := b⁻¹; let v : ℝ := a⁻¹
  have hu0 : 0 < u := inv_pos.mpr (ha0.trans hab); have hv0 : 0 < v := inv_pos.mpr ha0
  have huv : u < v := inv_strictAnti₀ ha0 hab
  have hv1 : 1 < v := ((one_lt_inv₀ (ha0.trans hab)).mpr hb1).trans huv
  have hquot : Tendsto (fun t : ℝ ↦ (u / v) ^ t - 1) atTop (𝓝 (-1)) := by
    simpa only [zero_sub] using (tendsto_rpow_atTop_of_base_lt_one (u / v)
      (by linarith [div_pos hu0 hv0]) ((div_lt_one hv0).mpr huv)).sub_const 1
  have hdiff_t : Tendsto (fun t : ℝ ↦ u ^ t - v ^ t) atTop atBot := by
    refine tendsto_atBot_mono' atTop ?_
      ((tendsto_rpow_atTop_of_base_gt_one v hv1).const_mul_atTop_of_neg
        (by norm_num : -(1 / 2 : ℝ) < 0))
    filter_upwards [hquot.eventually_le_const (by norm_num : (-1 : ℝ) < -(1 / 2)),
      eventually_ge_atTop (0 : ℝ)] with t htq _
    have hfac : u ^ t - v ^ t = v ^ t * ((u / v) ^ t - 1) := by
      rw [Real.div_rpow hu0.le hv0.le]; field_simp [(Real.rpow_pos_of_pos hv0 t).ne']
    have hvt := Real.rpow_nonneg hv0.le t; rw [hfac]; nlinarith
  have hdiff :
      Tendsto (fun lam : ℝ ↦ b ^ (1 / (1 - lam)) - a ^ (1 / (1 - lam))) (𝓝[>] 1) atBot := by
    refine (hdiff_t.comp (tendsto_inv_nhdsGT_zero.comp tendsto_sub_one_nhdsGT_one)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with lam _
    dsimp only [Function.comp_def, u, v]
    rw [show 1 / (1 - lam) = -((lam - 1)⁻¹) by rw [one_div, ← inv_neg, neg_sub],
      Real.rpow_neg (ha0.trans hab).le, Real.rpow_neg ha0.le,
      Real.inv_rpow (ha0.trans hab).le, Real.inv_rpow ha0.le]
  refine (Real.tendsto_exp_atBot.comp (tendsto_mul_atBot_nhdsGT_one hdiff)).congr'
    (eventually_mem_nhdsWithin.mono fun lam hlam ↦ ?_)
  dsimp only [Function.comp_def, a, b]
  rw [powerBump_of_lt_eq_simpl hlam (by rwa [abs_of_pos hδ0]),
    powerBump_of_lt_eq_simpl hlam (by rw [abs_of_pos (half_pos hδ0)]; linarith), ← Real.exp_sub]
  congr 1; ring

/-- Normalized Dirac-delta approximation for functions continuous on `[-1, 1]` (Section 5). -/
theorem tendsto_integral_powerBump_mul_div_of_continuousOn {φ : ℝ → ℝ}
    (hφ : ContinuousOn φ (Icc (-1 : ℝ) 1)) :
    Tendsto (fun lam ↦ (∫ x, powerBump x lam * φ x) / (∫ x, powerBump x lam))
      (𝓝[>] 1) (𝓝 (φ 0)) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨δ', hδ'_pos, hδ'⟩ := Metric.continuousWithinAt_iff.mp
    (hφ 0 ⟨by norm_num, by norm_num⟩) (ε / 2) (half_pos hε)
  let δ : ℝ := min (δ' / 2) (1 / 2)
  have hδ0 : 0 < δ := lt_min (half_pos hδ'_pos) (by norm_num)
  have hδ1 : δ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn hφ
  let C : ℝ := max (M + |φ 0|) 0
  have hC0 : 0 ≤ C := le_max_right _ _
  have hC_bound : ∀ x ∈ Icc (-1 : ℝ) 1, |φ x - φ 0| ≤ C := fun x hx ↦ by
    have hMx : |φ x| ≤ M := by simpa [Real.norm_eq_abs] using hM x hx
    linarith [abs_sub (φ x) (φ 0), le_max_left (M + |φ 0|) 0]
  have htail : Tendsto (fun lam ↦ (2 * C / δ) * (powerBump δ lam / powerBump (δ / 2) lam))
      (𝓝[>] 1) (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul (tendsto_powerBump_ratio_one_right hδ0 hδ1)
  filter_upwards [self_mem_nhdsWithin, htail.eventually (Metric.ball_mem_nhds 0 (half_pos hε))]
    with lam hlam htail_lt
  have hlam' : 1 < lam := mem_Ioi.mp hlam
  have hI_pos := integral_powerBump_pos hlam'; have hI_int := integrable_powerBump hlam'
  have hφ_int : Integrable (fun x ↦ powerBump x lam * φ x) := by
    rw [powerBump_mul_eq_indicator φ lam, integrable_indicator_iff measurableSet_Icc]
    exact ((continuous_powerBump hlam').continuousOn.mul hφ).integrableOn_Icc
  have hdiff_eq : (∫ x, powerBump x lam * φ x) / (∫ x, powerBump x lam) - φ 0 =
      (∫ x, powerBump x lam * (φ x - φ 0)) / (∫ x, powerBump x lam) := by
    rw [show ∫ x, powerBump x lam * (φ x - φ 0) =
        (∫ x, powerBump x lam * φ x) - (∫ x, powerBump x lam) * φ 0 by
      simp_rw [mul_sub]; rw [integral_sub hφ_int (hI_int.mul_const _), integral_mul_const],
      sub_div, mul_div_cancel_left₀ _ hI_pos.ne']
  rw [Real.dist_eq, hdiff_eq, abs_div, abs_of_pos hI_pos, div_lt_iff₀ hI_pos]
  let s₁ : Set ℝ := Ioo (-δ) δ; let s₂ : Set ℝ := Icc (-1 : ℝ) 1 \ Ioo (-δ) δ
  have hs₁_sub : s₁ ⊆ Icc (-1 : ℝ) 1 := fun _ hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hint_abs : IntegrableOn (fun x ↦ powerBump x lam * |φ x - φ 0|) (Icc (-1 : ℝ) 1) :=
    ((continuous_powerBump hlam').continuousOn.mul (hφ.sub continuousOn_const).abs).integrableOn_Icc
  have h_abs_le : |∫ x, powerBump x lam * (φ x - φ 0)| ≤
      (∫ x in s₁, powerBump x lam * |φ x - φ 0|) +
      (∫ x in s₂, powerBump x lam * |φ x - φ 0|) := by
    have h1 : |∫ x, powerBump x lam * (φ x - φ 0)| ≤
        ∫ x in Icc (-1 : ℝ) 1, powerBump x lam * |φ x - φ 0| :=
      abs_integral_le_integral_abs.trans_eq (by
        rw [← integral_indicator measurableSet_Icc, ← powerBump_mul_eq_indicator _ lam]
        exact integral_congr_ae (Eventually.of_forall fun x ↦ by
          dsimp only; rw [abs_mul, abs_of_nonneg (powerBump_nonneg x lam)]))
    rwa [← Set.union_sdiff_cancel hs₁_sub, setIntegral_union disjoint_sdiff_self_right
      (measurableSet_Icc.diff measurableSet_Ioo) (hint_abs.mono_set hs₁_sub)
      (hint_abs.mono_set Set.sdiff_subset)] at h1
  have hs₁_bound : ∫ x in s₁, powerBump x lam * |φ x - φ 0| ≤ (ε / 2) * ∫ x, powerBump x lam := by
    refine (setIntegral_mono_on (hint_abs.mono_set hs₁_sub) (hI_int.integrableOn.mul_const _)
      measurableSet_Ioo fun x hx ↦ mul_le_mul_of_nonneg_left (le_of_lt (hδ' (hs₁_sub hx) (by
        rw [Real.dist_eq, sub_zero, abs_lt]
        have hlt : δ < δ' := (min_le_left _ _).trans_lt (half_lt_self hδ'_pos)
        exact ⟨by linarith [hx.1], by linarith [hx.2]⟩))) (powerBump_nonneg x lam)).trans ?_
    rw [integral_mul_const, mul_comm]
    exact mul_le_mul_of_nonneg_left
      (setIntegral_le_integral hI_int (Eventually.of_forall fun x ↦ powerBump_nonneg x lam))
      (half_pos hε).le
  have hs₂_bound : ∫ x in s₂, powerBump x lam * |φ x - φ 0| ≤ 2 * C * powerBump δ lam := by
    have hle1 := setIntegral_mono_on (hint_abs.mono_set Set.sdiff_subset)
      ((continuousOn_const.integrableOn_Icc).mono_set Set.sdiff_subset)
      (measurableSet_Icc.diff measurableSet_Ioo) fun x hx ↦ mul_le_mul
        (powerBump_le_of_abs_le hlam' (by
          rw [abs_of_pos hδ0]; exact not_lt.mp fun hlt ↦ hx.2 (abs_lt.mp hlt)))
        (hC_bound x hx.1) (abs_nonneg _) (powerBump_nonneg δ lam)
    have hvol : volume.real s₂ ≤ 2 :=
      (MeasureTheory.measureReal_mono Set.sdiff_subset
        (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)).trans
        (by rw [Real.volume_real_Icc]; norm_num)
    simp only [setIntegral_const, smul_eq_mul] at hle1
    exact hle1.trans ((mul_le_mul_of_nonneg_right hvol
      (mul_nonneg (powerBump_nonneg δ lam) hC0)).trans_eq (by ring))
  have hI_lower : δ * powerBump (δ / 2) lam ≤ ∫ x, powerBump x lam := by
    have h1 : δ * powerBump (δ / 2) lam =
        ∫ _ in Icc (-(δ / 2)) (δ / 2), powerBump (δ / 2) lam := by
      rw [setIntegral_const, smul_eq_mul,
        Real.volume_real_Icc_of_le (by linarith : -(δ / 2) ≤ δ / 2)]; ring
    exact h1 ▸ (setIntegral_mono_on (integrableOn_const (by simp)) hI_int.integrableOn
      measurableSet_Icc fun x hx ↦ powerBump_le_of_abs_le hlam'
        (by rw [abs_of_pos (half_pos hδ0)]; exact abs_le.mpr hx)).trans
      (setIntegral_le_integral hI_int (Eventually.of_forall fun x ↦ powerBump_nonneg x lam))
  have htail_val : 2 * C * powerBump δ lam < (ε / 2) * ∫ x, powerBump x lam := by
    have hpos_half := powerBump_pos_of_lt (by rw [abs_of_pos (half_pos hδ0)]; linarith) lam
    have hratio_nn : 0 ≤ (2 * C / δ) * (powerBump δ lam / powerBump (δ / 2) lam) :=
      mul_nonneg (div_nonneg (mul_nonneg zero_le_two hC0) hδ0.le)
        (div_nonneg (powerBump_nonneg _ _) (powerBump_nonneg _ _))
    have hball : (2 * C / δ) * (powerBump δ lam / powerBump (δ / 2) lam) < ε / 2 := by
      simpa only [Real.dist_eq, sub_zero, abs_of_nonneg hratio_nn] using
        Metric.mem_ball.mp htail_lt
    calc 2 * C * powerBump δ lam
        = (2 * C / δ) * (powerBump δ lam / powerBump (δ / 2) lam) *
            (δ * powerBump (δ / 2) lam) := by field_simp [hδ0.ne', hpos_half.ne']
      _ ≤ (2 * C / δ) * (powerBump δ lam / powerBump (δ / 2) lam) * ∫ x, powerBump x lam :=
        mul_le_mul_of_nonneg_left hI_lower hratio_nn
      _ < (ε / 2) * ∫ x, powerBump x lam := mul_lt_mul_of_pos_right hball hI_pos
  linarith [h_abs_le, hs₁_bound, hs₂_bound, htail_val]

/-- Normalized Dirac-delta approximation for globally continuous functions (Section 5). -/
theorem tendsto_integral_powerBump_mul_div {φ : ℝ → ℝ} (hφ : Continuous φ) :
    Tendsto (fun lam ↦ (∫ x, powerBump x lam * φ x) / (∫ x, powerBump x lam))
      (𝓝[>] 1) (𝓝 (φ 0)) :=
  tendsto_integral_powerBump_mul_div_of_continuousOn hφ.continuousOn

/-- Link between `max 0 (1 - x ^ 2)` and `MeasureTheory.epanechnikovKernel` (Section 5). -/
theorem max_zero_one_sub_sq_eq_epanechnikovKernel (x : ℝ) :
    max 0 (1 - x ^ 2) = (4 / 3 : ℝ) * MeasureTheory.epanechnikovKernel x := by
  rw [MeasureTheory.epanechnikovKernel_apply]
  by_cases hx : |x| ≤ 1
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hx h,
      max_eq_right (sub_nonneg.mpr ((sq_le_one_iff_abs_le_one x).mpr hx))]; ring
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx,
      max_eq_left (sub_nonpos.mpr ((one_lt_sq_iff_one_lt_abs x).mpr (not_le.mp hx)).le), mul_zero]

/-- Pointwise limit as `λ → +∞`: `b(x, λ) → max 0 (1 - x ^ 2)` (Section 5). -/
theorem tendsto_powerBump_atTop (x : ℝ) :
    Tendsto (fun lam ↦ powerBump x lam) atTop (𝓝 (max 0 (1 - x ^ 2))) := by
  by_cases hx0 : x = 0
  · subst hx0; simp only [sq, mul_zero, sub_zero, zero_le_one, max_eq_right, powerBump_zero_left,
      tendsto_const_nhds]
  · by_cases hx1 : |x| < 1
    · have hu_pos : 0 < 1 - x ^ 2 := sub_pos.mpr ((sq_lt_one_iff_abs_lt_one x).mpr hx1)
      have hlog_ne : Real.log (1 - x ^ 2) ≠ 0 :=
        (Real.log_neg hu_pos (sub_lt_self 1 (sq_pos_of_ne_zero hx0))).ne
      rw [max_eq_right hu_pos.le]
      let z : ℝ → ℝ := fun lam ↦ Real.log (1 - x ^ 2) / (1 - lam)
      have h1sub : Tendsto (fun lam : ℝ ↦ 1 - lam) atTop atBot :=
        (tendsto_atBot_add_const_left atTop (1 : ℝ) tendsto_neg_atTop_atBot).congr
          fun lam ↦ (sub_eq_add_neg 1 lam).symm
      have hz0 : Tendsto z atTop (𝓝[≠] 0) := tendsto_nhdsWithin_iff.mpr
        ⟨(tendsto_const_nhds (x := Real.log (1 - x ^ 2))).div_atBot h1sub,
          (eventually_gt_atTop (1 : ℝ)).mono fun _ hlam ↦
            div_ne_zero hlog_ne (sub_ne_zero.mpr hlam.ne)⟩
      have hslope : Tendsto (fun t : ℝ ↦ (Real.exp t - 1) / t) (𝓝[≠] 0) (𝓝 1) :=
        (hasDerivAt_iff_tendsto_slope.mp (by simpa using Real.hasDerivAt_exp 0)).congr'
          (eventuallyEq_of_mem self_mem_nhdsWithin fun t _ ↦ by
            simp [slope_def_field, Real.exp_zero])
      have hcoeff : Tendsto (fun lam : ℝ ↦ (lam / (lam - 1)) * Real.log (1 - x ^ 2))
          atTop (𝓝 (Real.log (1 - x ^ 2))) := by
        have h1 : Tendsto (fun lam : ℝ ↦ lam / (lam - 1)) atTop (𝓝 1) :=
          (by simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub
            tendsto_inv_atTop_zero).inv₀ (by norm_num) :
            Tendsto (fun lam : ℝ ↦ (1 - lam⁻¹)⁻¹) atTop (𝓝 1)).congr'
            ((eventually_gt_atTop (1 : ℝ)).mono fun lam hlam ↦ by
              field_simp [(by linarith : lam ≠ 0), sub_ne_zero.mpr hlam.ne'])
        simpa only [one_mul] using h1.mul tendsto_const_nhds
      have hexp_arg : Tendsto (fun lam : ℝ ↦ lam * (1 - (1 - x ^ 2) ^ (1 / (1 - lam))))
          atTop (𝓝 (Real.log (1 - x ^ 2))) := by
        have hprod := hcoeff.mul (hslope.comp hz0); rw [mul_one] at hprod
        refine hprod.congr' ((eventually_gt_atTop (1 : ℝ)).mono fun lam hlam ↦ ?_)
        dsimp only [Function.comp_def, z]
        rw [Real.rpow_def_of_pos hu_pos,
          show Real.log (1 - x ^ 2) * (1 / (1 - lam)) = Real.log (1 - x ^ 2) / (1 - lam) by
            rw [one_div, div_eq_mul_inv]]
        field_simp [sub_ne_zero.mpr hlam.ne, hlog_ne]; ring
      have hexp_lim : Tendsto (fun lam ↦ Real.exp (lam * (1 - (1 - x ^ 2) ^ (1 / (1 - lam)))))
          atTop (𝓝 (1 - x ^ 2)) := by
        simpa only [Function.comp_def, Real.exp_log hu_pos] using
          Real.continuous_exp.continuousAt.tendsto.comp hexp_arg
      exact hexp_lim.congr'
        ((eventually_gt_atTop (1 : ℝ)).mono fun lam hlam ↦ (powerBump_of_lt_eq_simpl hlam hx1).symm)
    · rw [max_eq_left (by linarith [(one_le_sq_iff_one_le_abs x).mpr (not_lt.mp hx1)])]
      exact tendsto_const_nhds.congr'
        (Eventually.of_forall fun lam ↦ (powerBump_of_one_le (not_lt.mp hx1) lam).symm)

/-- Pointwise limit as `λ → +∞` in terms of `MeasureTheory.epanechnikovKernel` (Section 5). -/
theorem tendsto_powerBump_atTop_epanechnikov (x : ℝ) :
    Tendsto (fun lam ↦ powerBump x lam) atTop
      (𝓝 ((4 / 3 : ℝ) * MeasureTheory.epanechnikovKernel x)) := by
  simpa only [max_zero_one_sub_sq_eq_epanechnikovKernel] using tendsto_powerBump_atTop x

/-- Integral convergence `∫ x, powerBump x lam → 4 / 3` as `λ → +∞` (Section 5). -/
theorem tendsto_integral_powerBump_atTop :
    Tendsto (fun lam ↦ ∫ x, powerBump x lam) atTop (𝓝 (4 / 3 : ℝ)) := by
  let bound : ℝ → ℝ := (Icc (-1 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ))
  have hlim := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (μ := volume) (F := fun lam x ↦ powerBump x lam)
    (f := fun x ↦ (4 / 3 : ℝ) * MeasureTheory.epanechnikovKernel x) bound
    ((eventually_gt_atTop (1 : ℝ)).mono fun _ hlam ↦
      (continuous_powerBump hlam).aestronglyMeasurable)
    ((eventually_gt_atTop (1 : ℝ)).mono fun lam hlam ↦ Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (powerBump_nonneg x lam)]
      by_cases hx : x ∈ Icc (-1 : ℝ) 1
      · simp [bound, hx, powerBump_le_one hlam x]
      · simp [bound, hx, powerBump_of_one_le (one_le_abs_of_not_mem_Icc hx)])
    ((integrableOn_const (by simp)).integrable_indicator measurableSet_Icc)
    (Eventually.of_forall tendsto_powerBump_atTop_epanechnikov)
  simpa only [show ∫ x : ℝ, (4 / 3 : ℝ) * MeasureTheory.epanechnikovKernel x = (4 / 3 : ℝ) by
    rw [integral_const_mul, MeasureTheory.isSymmetricSmoothingDensity_epanechnikovKernel
      |>.isFirstMomentDensity.integral_eq_one, mul_one]] using hlim

end Papers.arxiv_2502_10647
