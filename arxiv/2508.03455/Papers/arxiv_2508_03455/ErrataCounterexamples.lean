module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haruki Takemura, "Error estimates of fully
   semi-Lagrangian schemes for diffusive conservation laws", arXiv:2508.03455,
   https://arxiv.org/abs/2508.03455. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2508_03455.Defs
public import Papers.arxiv_2508_03455.InterpolationOperators
public import Papers.arxiv_2508_03455.SplineInterpolation

import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Topology.MetricSpace.Contracting
import Papers.arxiv_2508_03455.AdvectiveStability
import Papers.arxiv_2508_03455.ConvergenceL2
import Papers.arxiv_2508_03455.PeriodicSobolev

/-!
# Counterexamples for Source Discrepancies in `arXiv:2508.03455v2`

Genuine-carrier counterexamples for `\label{SL-V}` / `\label{SL-V-Hermite}` (reversed operator
composition order), `\label{dSL-V-Hermite}` ($\tilde{U}^n$ vs $\tilde{U}^{n-1}$ numerator), and
`(P1)`/`(P2)` without `IsHsProjection`.

## Main declarations

* `Papers.arxiv_2508_03455.erratumReversedF`, `erratumReversedV`,
  `erratum_reversed_operator_order`
* `Papers.arxiv_2508_03455.erratumNonProjIh`, `erratumNonProjV`,
  `hasOrthogonalSeminorm_erratumNonProjIh`, `hasL2InterpBound_erratumNonProjIh`,
  `memPeriodicHs_erratumNonProjIh`, `linear_erratumNonProjIh`,
  `erratum_missing_projection_lemma_2`
* `Papers.arxiv_2508_03455.erratumHermiteMesh`, `erratumHermiteIh`, `erratumGridU`,
  `erratum_hermite_grid_numerator`

## Source correspondence

* `FSL_main.tex` (`arXiv:2508.03455v2`); see
  `Papers/arxiv_2508_03455/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2508_03455

open MeasureTheory Set Filter Polynomial
open scoped ENNReal ContDiff

/-! ### 1. Shared Trigonometric Integral and Sobolev Helpers -/

private theorem hasDerivAt_eq {f g : ℝ → ℝ} {f' g' x : ℝ} (h : HasDerivAt f f' x)
    (hfg : ∀ y, f y = g y) (h' : f' = g') : HasDerivAt g g' x :=
  (h.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ (hfg y).symm)).congr_deriv h'

private theorem memPeriodicHs_two_of_contDiff {v : UnitAddCircle → ℝ}
    (hv : ContDiff ℝ ∞ (periodicLift v)) : MemPeriodicHs 2 v :=
  (memPeriodicHs_succ_iff 1 v).mpr ⟨hv.of_le (by simp), fun _ _ _ ↦ ((show ContDiff ℝ (1 : ℕ∞ω)
      (iteratedDeriv 1 (periodicLift v)) from iteratedDeriv_one (f := periodicLift v) ▸
        (contDiff_succ_iff_deriv.mp (hv.of_le (by simp))).2.2).contDiffOn
      |>.absolutelyContinuousOnInterval),
    memLp_two_unitAddCircle_of_continuous
      (continuous_periodicIteratedDeriv_of_contDiff le_rfl (hv.of_le (by simp)))⟩

private theorem wInftySeminormR_le_of_forall_le {k : ℕ} {f : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hcont : Continuous (iteratedDeriv k f)) (hf : ∀ x : ℝ, |iteratedDeriv k f x| ≤ C) :
    MemLp (iteratedDeriv k f) ∞ (volume : Measure ℝ) ∧ wInftySeminormR k f ≤ C := by
  have hae : ∀ᵐ x ∂(volume : Measure ℝ), ‖iteratedDeriv k f x‖ ≤ C :=
    Eventually.of_forall fun x ↦ (Real.norm_eq_abs _).trans_le (hf x)
  refine ⟨memLp_top_of_bound hcont.aestronglyMeasurable C hae, ?_⟩
  rw [wInftySeminormR_def, ← MeasureTheory.toReal_eLpNorm,
    MeasureTheory.eLpNorm_exponent_top hcont.aestronglyMeasurable]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (MeasureTheory.eLpNormEssSup_le_of_ae_bound hae)).trans_eq (ENNReal.toReal_ofReal hC)

private theorem integral_cos_two_pi_mul (n : ℕ) :
    ∫ x in (0 : ℝ)..1, Real.cos (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * x) = 0 := by
  let c : ℝ := 2 * Real.pi * ((n + 1 : ℕ) : ℝ); have hc : c ≠ 0 := by positivity
  have hd : ∀ x : ℝ, HasDerivAt (fun t ↦ Real.sin (c * t) / c) (Real.cos (c * x)) x := fun x ↦
    hasDerivAt_eq (((hasDerivAt_id x).const_mul c).sin.div_const c)
      (fun _ ↦ by simp only [id_eq]) (by simp only [id_eq]; field_simp [hc])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hd x)
    ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1),
    show c * 1 = ((2 * (n + 1) : ℕ) : ℝ) * Real.pi by dsimp [c]; push_cast; ring,
    Real.sin_nat_mul_pi]; simp

private noncomputable def cosWave (n : ℕ) (a b x : ℝ) : ℝ :=
  a + b * Real.cos (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * x)

private theorem periodic_cosWave (n : ℕ) (a b : ℝ) : Function.Periodic (cosWave n a b) 1 :=
  fun x ↦ by dsimp [cosWave]; rw [show 2 * Real.pi * ((n + 1 : ℕ) : ℝ) * (x + 1) =
    2 * Real.pi * ((n + 1 : ℕ) : ℝ) * x + ((n + 1 : ℕ) : ℝ) * (2 * Real.pi) by ring,
    Real.cos_add_nat_mul_two_pi]

private theorem contDiff_cosWave (n : ℕ) (a b : ℝ) : ContDiff ℝ ∞ (cosWave n a b) :=
  contDiff_const.add (contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)))

private theorem deriv_cosWave (n : ℕ) (a b : ℝ) :
    deriv (cosWave n a b) = fun x ↦ -(2 * Real.pi * ((n + 1 : ℕ) : ℝ)) * b *
      Real.sin (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * x) := funext fun x ↦
  (hasDerivAt_eq ((hasDerivAt_const x a).add
    (((hasDerivAt_id x).const_mul (2 * Real.pi * ((n + 1 : ℕ) : ℝ))).cos.const_mul b))
    (fun _ ↦ by simp only [Pi.add_apply, id_eq]; rfl) (by simp only [id_eq]; ring)).deriv

private theorem iteratedDeriv_two_cosWave (n : ℕ) (a b : ℝ) :
    iteratedDeriv 2 (cosWave n a b) =
      cosWave n 0 (-((2 * Real.pi * ((n + 1 : ℕ) : ℝ)) ^ 2 * b)) := funext fun x ↦ by
  rw [iteratedDeriv_succ', iteratedDeriv_one, deriv_cosWave]
  exact (hasDerivAt_eq (g := fun y ↦ -(2 * Real.pi * ((n + 1 : ℕ) : ℝ)) * b *
      Real.sin (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * y))
    (((hasDerivAt_id x).const_mul (2 * Real.pi * ((n + 1 : ℕ) : ℝ))).sin.const_mul
      (-(2 * Real.pi * ((n + 1 : ℕ) : ℝ)) * b))
    (fun _ ↦ by simp only [id_eq]) (by simp only [id_eq, cosWave]; ring)).deriv

private theorem integral_cos_two_pi_mul_sq (n : ℕ) :
    ∫ x in (0 : ℝ)..1, (Real.cos (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * x)) ^ 2 = 1 / 2 := by
  have hfun : (fun x : ℝ ↦ (Real.cos (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * x)) ^ 2) = fun x ↦
      (1 / 2 : ℝ) + (1 / 2 : ℝ) * Real.cos (2 * Real.pi * (((2 * n + 1 : ℕ) + 1 : ℕ) : ℝ) * x) :=
    funext fun x ↦ by
      have hc := Real.cos_two_mul (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * x)
      rw [show 2 * (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * x) =
        2 * Real.pi * (((2 * n + 1 : ℕ) + 1 : ℕ) : ℝ) * x by push_cast; ring] at hc; linarith
  have hci : IntervalIntegrable (fun x : ℝ ↦ (1 / 2 : ℝ) *
      Real.cos (2 * Real.pi * (((2 * n + 1 : ℕ) + 1 : ℕ) : ℝ) * x)) volume 0 1 :=
    ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).const_mul _).intervalIntegrable
      0 1
  rw [hfun, intervalIntegral.integral_add intervalIntegrable_const hci,
    intervalIntegral.integral_const_mul, integral_cos_two_pi_mul (2 * n + 1),
    intervalIntegral.integral_const]; norm_num

private theorem intervalIntegral_add_mul_cos_sq (n : ℕ) (a b : ℝ) :
    ∫ x in (0 : ℝ)..1, cosWave n a b x ^ 2 = a ^ 2 + b ^ 2 / 2 := by
  have hco : Continuous fun x : ℝ ↦ Real.cos (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * x) :=
    Real.continuous_cos.comp (continuous_const.mul continuous_id)
  have hc1 : IntervalIntegrable (fun x : ℝ ↦ Real.cos (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * x))
      volume 0 1 := hco.intervalIntegrable 0 1
  have hc2 : IntervalIntegrable (fun x : ℝ ↦ (Real.cos (2 * Real.pi *
      ((n + 1 : ℕ) : ℝ) * x)) ^ 2) volume 0 1 := (hco.pow 2).intervalIntegrable 0 1
  rw [show (fun x : ℝ ↦ cosWave n a b x ^ 2) = fun x ↦
      a ^ 2 + 2 * a * b * Real.cos (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * x) +
        b ^ 2 * (Real.cos (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * x)) ^ 2 from
      funext fun _ ↦ by dsimp [cosWave]; ring,
    intervalIntegral.integral_add (intervalIntegrable_const.add (hc1.const_mul _))
      (hc2.const_mul _), intervalIntegral.integral_add intervalIntegrable_const (hc1.const_mul _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_cos_two_pi_mul n, integral_cos_two_pi_mul_sq n]
  ring

private theorem lpNormT_two_sq_cosWave {v : UnitAddCircle → ℝ} (n : ℕ) (a b : ℝ)
    (hv : periodicLift v = cosWave n a b) : lpNormT 2 v ^ 2 = a ^ 2 + b ^ 2 / 2 := by
  rw [lpNormT_two_sq_eq_intervalIntegral (memLp_two_unitAddCircle_of_continuous
    (continuous_of_periodicLift (hv ▸ (contDiff_cosWave n a b).continuous))), hv]
  exact intervalIntegral_add_mul_cos_sq n a b

private theorem sobolevSeminormT_two_sq_cosWave {v : UnitAddCircle → ℝ} (n : ℕ) (a b : ℝ)
    (hv : periodicLift v = cosWave n a b) :
    sobolevSeminormT 2 2 v ^ 2 = (2 * Real.pi * ((n + 1 : ℕ) : ℝ)) ^ 4 * b ^ 2 / 2 := by
  rw [sobolevSeminormT_two_sq_eq_intervalIntegral
    (memPeriodicHs_two_of_contDiff (hv ▸ contDiff_cosWave n a b)),
    hv, iteratedDeriv_two_cosWave, intervalIntegral_add_mul_cos_sq n]; ring

/-! ### 2. Counterexample 1: Reversed Operator Order -/

/-- Smooth bounded flux $f(\xi) = \sin \xi + 1$ used in `erratum_reversed_operator_order`. -/
noncomputable def erratumReversedF (y : ℝ) : ℝ := Real.sin y + 1

/-- Unfolding identity for `erratumReversedF`. -/
theorem erratumReversedF_def (y : ℝ) : erratumReversedF y = Real.sin y + 1 := by rfl

/-- Smooth 1-periodic profile $v(x) = \cos(2\pi x)$ on `UnitAddCircle`. -/
noncomputable def erratumReversedV : UnitAddCircle → ℝ :=
  Function.Periodic.lift (periodic_cosWave 0 0 1)

@[simp]
theorem erratumReversedV_coe (x : ℝ) :
    erratumReversedV (x : UnitAddCircle) = Real.cos (2 * Real.pi * x) := by
  rw [erratumReversedV, Function.Periodic.lift_coe]; simp [cosWave]

/-- `erratumReversedF` lies in $W^{2,\infty}(\mathbb{R})$ with $|f|_{1,\infty} \le 1$. -/
theorem memWInftyR_erratumReversedF :
    MemWInftyR 2 erratumReversedF ∧ wInftySeminormR 1 erratumReversedF ≤ 1 := by
  have hd1 : iteratedDeriv 1 erratumReversedF = Real.cos := by
    rw [iteratedDeriv_one]; exact funext fun y ↦ ((Real.hasDerivAt_sin y).add_const 1).deriv
  have hd2 : iteratedDeriv 2 erratumReversedF = fun y ↦ -Real.sin y := funext fun y ↦ by
    rw [iteratedDeriv_succ, hd1]; exact (Real.hasDerivAt_cos y).deriv
  have hm0 := wInftySeminormR_le_of_forall_le (k := 0) (f := erratumReversedF) (C := 2)
    (by norm_num) (Real.continuous_sin.add continuous_const) fun y ↦ by
      have := abs_le.mp (Real.abs_sin_le_one y)
      rw [iteratedDeriv_zero, erratumReversedF_def]; exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hm1 := wInftySeminormR_le_of_forall_le (k := 1) (f := erratumReversedF) (C := 1)
    (by norm_num) (hd1 ▸ Real.continuous_cos) (hd1 ▸ Real.abs_cos_le_one)
  have hm2 := wInftySeminormR_le_of_forall_le (k := 2) (f := erratumReversedF) (C := 1)
    (by norm_num) (by rw [hd2]; exact Real.continuous_sin.neg)
    fun y ↦ by rw [hd2, abs_neg]; exact Real.abs_sin_le_one y
  refine ⟨(memWInftyR_succ_iff 1 erratumReversedF).mpr ⟨Real.contDiff_sin.add contDiff_const,
    fun _ _ _ ↦ by rw [hd1]; exact
      (Real.contDiff_cos : ContDiff ℝ 1 Real.cos).contDiffOn.absolutelyContinuousOnInterval,
    fun k hk ↦ by interval_cases k <;> [exact hm0.1; exact hm1.1; exact hm2.1]⟩, hm1.2⟩

/-- `erratumReversedV` lies in $H^2(\mathbb{T})$ with $|v|_{1,\infty} \le 2\pi$. -/
theorem memPeriodicHs_erratumReversedV :
    MemPeriodicHs 2 erratumReversedV ∧ sobolevSeminormT 1 ∞ erratumReversedV ≤ 2 * Real.pi := by
  have hlift : periodicLift erratumReversedV = cosWave 0 0 1 := by
    ext x; rw [periodicLift_apply, erratumReversedV_coe]; simp [cosWave]
  have hd : deriv (periodicLift erratumReversedV) =
      fun x ↦ -2 * Real.pi * Real.sin (2 * Real.pi * x) := by
    rw [hlift, deriv_cosWave]; ext x
    simp only [zero_add, Nat.cast_one, mul_one]; ring
  refine ⟨memPeriodicHs_two_of_contDiff (hlift ▸ contDiff_cosWave 0 0 1), ?_⟩
  rw [sobolevSeminormT_def]; refine lpNormT_top_le_of_forall_le (by positivity) fun z ↦ ?_
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
  rw [periodicIteratedDeriv_coe, iteratedDeriv_one, hd, abs_mul, abs_mul, abs_neg,
    abs_of_pos two_pos, abs_of_pos Real.pi_pos]
  nlinarith [Real.abs_sin_le_one (2 * Real.pi * x), Real.pi_pos]

/-- Explicit counterexample proving that the printed operator order `\label{SL-V}` /
`\label{SL-V-Hermite}` disagrees with `semiLagrangianIter` (`\label{dSL-V}` and the main
convergence proofs). -/
theorem erratum_reversed_operator_order :
    ∃ (Ih : (UnitAddCircle → ℝ) → (UnitAddCircle → ℝ)) (ν dt : ℝ) (f : ℝ → ℝ)
      (v : UnitAddCircle → ℝ), 0 < ν ∧ 0 < dt ∧ dt < advectiveThreshold f v ∧
      dt < advectiveThreshold f (diffusiveStep ν dt v) ∧
      IsHsProjection 2 Ih ∧ Ih v = v ∧ MemWInftyR 2 f ∧ MemPeriodicHs 2 v ∧
      printedSemiLagrangianStep Ih ν dt f v ≠ semiLagrangianIter Ih ν dt f v 1 := by
  have hsqrt : Real.sqrt 2 * Real.sqrt (1 * (1 / 32 : ℝ)) = 1 / 4 := by
    rw [one_mul, ← Real.sqrt_mul (by norm_num), show (2 : ℝ) * (1 / 32) = (1 / 4) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hdiff_zero : diffusiveStep 1 (1 / 32) erratumReversedV = fun _ ↦ 0 := by
    ext z; obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective z
    rw [diffusiveStep_apply, hsqrt, ← QuotientAddGroup.mk_sub, ← QuotientAddGroup.mk_add,
      erratumReversedV_coe, erratumReversedV_coe,
      show 2 * Real.pi * (r - 1 / 4) = 2 * Real.pi * r - Real.pi / 2 by ring,
      show 2 * Real.pi * (r + 1 / 4) = 2 * Real.pi * r + Real.pi / 2 by ring,
      Real.cos_sub_pi_div_two, Real.cos_add_pi_div_two]; ring
  have hadv_zero : advectiveStep (1 / 32) erratumReversedF (fun _ ↦ 0) = fun _ ↦ 0 :=
    advectiveStep_eq_of_unique ((isAdvectiveFixedPoint_iff _ _ _ _).mpr fun _ ↦ rfl)
      fun _ hz ↦ funext fun x ↦ (isAdvectiveFixedPoint_iff _ _ _ _).mp hz x
  have hiter_zero : semiLagrangianIter id 1 (1 / 32) erratumReversedF erratumReversedV 1 0 = 0 := by
    rw [semiLagrangianIter_succ, semiLagrangianIter_zero, id_eq, id_eq, hdiff_zero, hadv_zero]
  have hthresh : (1 / 32 : ℝ) < advectiveThreshold erratumReversedF erratumReversedV := by
    rw [lt_advectiveThreshold_iff (by norm_num)]
    exact ⟨by norm_num, by nlinarith [memWInftyR_erratumReversedF.2,
      memPeriodicHs_erratumReversedV.2, sobolevSeminormT_nonneg 1 ∞ erratumReversedV,
      Real.pi_lt_four]⟩
  have hthresh_diff : (1 / 32 : ℝ) <
      advectiveThreshold erratumReversedF (diffusiveStep 1 (1 / 32) erratumReversedV) := by
    rw [lt_advectiveThreshold_iff (by norm_num), hdiff_zero,
      sobolevSeminormT_const le_rfl ∞ 0]
    norm_num
  have hfp : IsAdvectiveFixedPoint (1 / 32) erratumReversedF erratumReversedV
      (advectiveStep (1 / 32) erratumReversedF erratumReversedV) := by
    refine isAdvectiveFixedPoint_advectiveStep ?_
    choose w hw using fun x : UnitAddCircle ↦ show ∃ y,
        y = erratumReversedV (x - ↑(erratumReversedF y * (1 / 32))) from by
      obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective x
      let θ : ℝ → ℝ := fun y ↦ 2 * Real.pi * (r - (Real.sin y + 1) * (1 / 32))
      have hcw : ContractingWith (1 / 4 : NNReal) (fun y ↦ Real.cos (θ y)) := ⟨by norm_num,
        LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ by
          have hcos := Real.lipschitzWith_cos.dist_le_mul (θ y₁) (θ y₂)
          have hsin := Real.lipschitzWith_sin.dist_le_mul y₁ y₂
          simp only [NNReal.coe_one, one_mul, Real.dist_eq] at hcos hsin
          rw [show θ y₁ - θ y₂ = -(Real.pi / 16) * (Real.sin y₁ - Real.sin y₂) by
            dsimp only [θ]; ring, abs_mul, abs_neg,
            abs_of_pos (div_pos Real.pi_pos (by norm_num))] at hcos
          simp only [Real.dist_eq, show ((1 / 4 : NNReal) : ℝ) = 1 / 4 by norm_num]
          exact hcos.trans (by nlinarith [Real.pi_lt_four, abs_nonneg (Real.sin y₁ - Real.sin y₂)])⟩
      exact ⟨hcw.fixedPoint, by simpa only [θ, erratumReversedF_def, ← QuotientAddGroup.mk_sub,
        erratumReversedV_coe] using hcw.fixedPoint_isFixedPt.symm⟩
    exact ⟨w, (isAdvectiveFixedPoint_iff _ _ _ _).mpr fun x ↦ by
      rw [approxChar_apply, Function.comp_apply]; exact hw x⟩
  set w := advectiveStep (1 / 32) erratumReversedF erratumReversedV
  set a : ℝ := w ((1 / 4 : ℝ) : UnitAddCircle); set b : ℝ := w ((-1 / 4 : ℝ) : UnitAddCircle)
  set θa : ℝ := 2 * Real.pi * (Real.sin a + 1) / 32
  set θb : ℝ := 2 * Real.pi * (Real.sin b + 1) / 32
  have ha_eq : a = Real.sin θa := by
    have h := (isAdvectiveFixedPoint_iff _ _ _ _).mp hfp ((1 / 4 : ℝ) : UnitAddCircle)
    rw [approxChar_apply, Function.comp_apply, ← QuotientAddGroup.mk_sub, erratumReversedV_coe,
      erratumReversedF_def] at h
    exact h.trans (by rw [show 2 * Real.pi * (1 / 4 - (Real.sin a + 1) * (1 / 32)) =
      Real.pi / 2 - θa by dsimp only [θa]; ring, Real.cos_pi_div_two_sub])
  have hb_eq : b = -Real.sin θb := by
    have h := (isAdvectiveFixedPoint_iff _ _ _ _).mp hfp ((-1 / 4 : ℝ) : UnitAddCircle)
    rw [approxChar_apply, Function.comp_apply, ← QuotientAddGroup.mk_sub, erratumReversedV_coe,
      erratumReversedF_def] at h
    exact h.trans (by rw [show 2 * Real.pi * (-1 / 4 - (Real.sin b + 1) * (1 / 32)) =
      -(θb + Real.pi / 2) by dsimp only [θb]; ring, Real.cos_neg, Real.cos_add_pi_div_two])
  have hθ_bd : ∀ y : ℝ, (2 * Real.pi * (Real.sin y + 1) / 32) ∈ Icc 0 (1 / 2) := fun y ↦ by
    have hs := abs_le.mp (Real.abs_sin_le_one y); have : 0 ≤ Real.sin y + 1 := by linarith [hs.1]
    exact ⟨by positivity, by nlinarith [Real.pi_lt_four, hs.2]⟩
  have hθa_bd : θa ∈ Icc 0 (1 / 2) := hθ_bd a; have hθb_bd : θb ∈ Icc 0 (1 / 2) := hθ_bd b
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have h1 : 0 < Real.sin a + 1 := by
    linarith [Real.sin_nonneg_of_nonneg_of_le_pi (ha_eq ▸ Real.sin_nonneg_of_nonneg_of_le_pi
      hθa_bd.1 (by linarith [hθa_bd.2])) (by have := ha_eq ▸ Real.sin_le_one θa; linarith)]
  have hsin_a_pos : 0 < Real.sin a := Real.sin_pos_of_pos_of_lt_pi
    (ha_eq ▸ Real.sin_pos_of_pos_of_lt_pi (by dsimp [θa]; positivity) (by linarith [hθa_bd.2]))
    (by have := ha_eq ▸ Real.sin_le_one θa; linarith)
  have hsin_b_nonpos : Real.sin b ≤ 0 := Real.sin_nonpos_of_nonpos_of_neg_pi_le
    (by have := Real.sin_nonneg_of_nonneg_of_le_pi hθb_bd.1 (by linarith [hθb_bd.2]); linarith)
    (by have := Real.sin_le_one θb; linarith)
  have hsin_lt : Real.sin θb < Real.sin θa := Real.strictMonoOn_sin
    ⟨by linarith [Real.pi_pos, hθb_bd.1], by linarith [hθb_bd.2]⟩
    ⟨by linarith [Real.pi_pos, hθa_bd.1], by linarith [hθa_bd.2]⟩
    (by dsimp only [θa, θb]; nlinarith [Real.pi_pos])
  have hprinted_pos : 0 < printedSemiLagrangianStep id 1 (1 / 32) erratumReversedF
      erratumReversedV 0 := by
    rw [printedSemiLagrangianStep_def, id_eq, diffusiveStep_apply, hsqrt, zero_sub,
      ← QuotientAddGroup.mk_neg, show -(1 / 4 : ℝ) = -1 / 4 by norm_num, zero_add]
    change 0 < (1 / 2 : ℝ) * (b + a); rw [ha_eq, hb_eq]; linarith
  refine ⟨id, 1, 1 / 32, erratumReversedF, erratumReversedV, zero_lt_one, by norm_num, hthresh,
    hthresh_diff,
    (isHsProjection_iff 2 id).mpr ⟨fun _ hv ↦ hv, fun _ _ _ _ _ _ ↦ rfl, fun _ _ ↦ rfl⟩, rfl,
    memWInftyR_erratumReversedF.1, memPeriodicHs_erratumReversedV.1,
    fun heq ↦ by have h0 := congr_fun heq (0 : UnitAddCircle); linarith⟩

/-! ### 3. Counterexample 2: Missing `IsHsProjection` -/

/-- Non-idempotent operator $\mathcal{I}_h v(x) = v(x) + h^2 \int_0^1 \cos(2\pi t)
\partial_x^2 v(t)\, dt$ satisfying `(P1)` and `(P2)` while failing `\label{2-2}`,
and `\label{lem:w}`. -/
noncomputable def erratumNonProjIh (h : ℝ) (v : UnitAddCircle → ℝ) (x : UnitAddCircle) : ℝ :=
  v x + h ^ 2 * ∫ t in (0 : ℝ)..1, Real.cos (2 * Real.pi * t) *
    periodicIteratedDeriv 2 v (t : UnitAddCircle)

/-- Unfolding identity for `erratumNonProjIh`. -/
theorem erratumNonProjIh_def (h : ℝ) (v : UnitAddCircle → ℝ) :
    erratumNonProjIh h v = fun x ↦ v x + h ^ 2 * ∫ t in (0 : ℝ)..1,
      Real.cos (2 * Real.pi * t) * periodicIteratedDeriv 2 v (t : UnitAddCircle) := by rfl

private theorem periodicIteratedDeriv_two_add_const (u : UnitAddCircle → ℝ) (c : ℝ) :
    periodicIteratedDeriv 2 (fun x ↦ u x + c) = periodicIteratedDeriv 2 u := by
  ext z; obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective z
  rw [periodicIteratedDeriv_coe, periodicIteratedDeriv_coe, show periodicLift (fun x ↦ u x + c) =
      fun t ↦ periodicLift u t + c from by ext t; simp [periodicLift_apply], iteratedDeriv_succ',
    iteratedDeriv_one, iteratedDeriv_succ', iteratedDeriv_one, show deriv (fun t ↦
      periodicLift u t + c) = deriv (periodicLift u) from funext fun _ ↦ deriv_add_const c]

private theorem periodicIteratedDeriv_two_const_sub (c : ℝ) (u : UnitAddCircle → ℝ) :
    periodicIteratedDeriv 2 (fun x ↦ c - u x) = fun x ↦ -periodicIteratedDeriv 2 u x := by
  ext z; obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective z
  rw [periodicIteratedDeriv_coe, periodicIteratedDeriv_coe, show periodicLift (fun x ↦ c - u x) =
      fun t ↦ c - periodicLift u t from by ext t; simp [periodicLift_apply],
    iteratedDeriv_succ', iteratedDeriv_one, iteratedDeriv_succ', iteratedDeriv_one,
    show deriv (fun t ↦ c - periodicLift u t) = fun t ↦ -deriv (periodicLift u) t from
      funext fun _ ↦ deriv_const_sub c, show deriv (fun t ↦ -deriv (periodicLift u) t) =
      fun t ↦ -deriv (deriv (periodicLift u)) t from funext fun _ ↦ deriv.neg]

/-- `erratumNonProjIh h` satisfies `(P1)` (`HasOrthogonalSeminorm 2`) for $h \in \mathbb{R}$. -/
theorem hasOrthogonalSeminorm_erratumNonProjIh (h : ℝ) :
    HasOrthogonalSeminorm 2 (erratumNonProjIh h) := by
  rw [hasOrthogonalSeminorm_iff]; intro v w _ _
  let c (u : UnitAddCircle → ℝ) : ℝ := h ^ 2 * ∫ t in (0 : ℝ)..1,
    Real.cos (2 * Real.pi * t) * periodicIteratedDeriv 2 u (t : UnitAddCircle)
  have hdiff : (fun x ↦ v x - erratumNonProjIh h v x) = fun _ ↦ -c v :=
    funext fun _ ↦ by rw [erratumNonProjIh_def]; dsimp only [c]; ring
  have hIw : erratumNonProjIh h w = fun x ↦ w x + c w := rfl
  have hcomb : (fun x ↦ (v x - erratumNonProjIh h v x) - erratumNonProjIh h w x) =
      fun x ↦ (-c v - c w) - w x := by ext x; rw [congr_fun hdiff x, hIw]; ring
  rw [hdiff, sobolevSeminormT_const (by norm_num) 2 (-c v), zero_pow two_ne_zero, zero_add,
    hcomb, sobolevSeminormT_def, periodicIteratedDeriv_two_const_sub, lpNormT_neg, hIw,
    sobolevSeminormT_def, periodicIteratedDeriv_two_add_const, ← sobolevSeminormT_def]

/-- `erratumNonProjIh h` satisfies `(P2)` (`HasL2InterpBound 2 h 1`) for $h \in \mathbb{R}$. -/
theorem hasL2InterpBound_erratumNonProjIh (h : ℝ) :
    HasL2InterpBound 2 h 1 (erratumNonProjIh h) := by
  rw [hasL2InterpBound_iff]; refine ⟨zero_lt_one, fun v hv ↦ ?_⟩
  let g := periodicIteratedDeriv 2 v
  let c := h ^ 2 * ∫ t in (0 : ℝ)..1, Real.cos (2 * Real.pi * t) * g (t : UnitAddCircle)
  rw [show (fun x ↦ v x - erratumNonProjIh h v x) = fun _ ↦ -c from funext fun _ ↦ by
      rw [erratumNonProjIh_def]; dsimp only [c, g]; ring, lpNormT_const two_ne_zero (-c),
    abs_neg, one_mul, show |c| = h ^ 2 * |∫ t in (0 : ℝ)..1, Real.cos (2 * Real.pi * t) *
      g (t : UnitAddCircle)| by dsimp only [c]; rw [abs_mul, abs_of_nonneg (sq_nonneg h)]]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg h)
  have hg_lp : MemLp g 2 (volume : Measure UnitAddCircle) := hv.memLp_periodicIteratedDeriv le_rfl
  have hg_int1 : Integrable (fun x : UnitAddCircle ↦ |g x|) volume :=
    ((hg_lp.mono_exponent one_le_two).integrable le_rfl).abs
  have hcs_T : ∫ x : UnitAddCircle, |g x| ≤ lpNormT 2 g := by
    set M : ℝ := ∫ x : UnitAddCircle, |g x|
    have h0 : 0 ≤ ∫ x : UnitAddCircle, (|g x| - M) ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
    have hint1 : Integrable (fun x : UnitAddCircle ↦ g x ^ 2 - 2 * M * |g x|) volume :=
      hg_lp.integrable_sq.sub (hg_int1.const_mul (2 * M))
    rw [show (fun x : UnitAddCircle ↦ (|g x| - M) ^ 2) = fun x ↦ (g x ^ 2 - 2 * M * |g x|) + M ^ 2
        from funext fun x ↦ by linear_combination sq_abs (g x),
      integral_add hint1 (integrable_const _), integral_sub hg_lp.integrable_sq
        (hg_int1.const_mul (2 * M)), integral_const_mul, integral_const, smul_eq_mul,
      measureReal_def, volume_unitAddCircle_univ, ENNReal.toReal_one, one_mul] at h0
    rw [← lpNormT_two_sq_eq_integral hg_lp] at h0
    exact le_of_sq_le_sq (by linarith) (lpNormT_nonneg 2 g)
  have hint_cos : IntervalIntegrable
      (fun t : ℝ ↦ Real.cos (2 * Real.pi * t) * g (t : UnitAddCircle)) volume 0 1 :=
    (intervalIntegrable_zero_one_of_integrable ((hg_lp.mono_exponent one_le_two).integrable
      le_rfl)).continuousOn_mul (Real.continuous_cos.comp
        (continuous_const.mul continuous_id)).continuousOn
  refine ((intervalIntegral.abs_integral_le_integral_abs (μ := volume) zero_le_one).trans
    (intervalIntegral.integral_mono_on zero_le_one hint_cos.abs
      (intervalIntegrable_zero_one_of_integrable hg_int1) fun t _ ↦ by
        rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _)
          (Real.abs_cos_le_one _))).trans ?_
  rw [show ∫ t in (0 : ℝ)..1, |g (t : UnitAddCircle)| = ∫ x : UnitAddCircle, |g x| from by
    rw [integral_unitAddCircle_eq_intervalIntegral_zero]; simp [periodicLift_apply]]
  exact hcs_T.trans_eq (sobolevSeminormT_def 2 2 v).symm

/-- `erratumNonProjIh h` maps $H^2(\mathbb{T})$ into $H^2(\mathbb{T})$ for every
$h \in \mathbb{R}$. -/
theorem memPeriodicHs_erratumNonProjIh (h : ℝ) {w : UnitAddCircle → ℝ}
    (hw : MemPeriodicHs 2 w) : MemPeriodicHs 2 (erratumNonProjIh h w) := by
  let c : ℝ := h ^ 2 * ∫ t in (0 : ℝ)..1,
    Real.cos (2 * Real.pi * t) * periodicIteratedDeriv 2 w (t : UnitAddCircle)
  have h1 : MemPeriodicHs 2 (fun _ : UnitAddCircle ↦ (1 : ℝ)) := by
    refine memPeriodicHs_two_of_contDiff ?_
    rw [show periodicLift (fun _ : UnitAddCircle ↦ (1 : ℝ)) = fun _ ↦ 1 from by
      ext t; simp [periodicLift_apply]]
    exact contDiff_const
  simpa only [erratumNonProjIh_def, one_mul, mul_one] using memPeriodicHs_linearComb 1 c hw h1

/-- `erratumNonProjIh h` is linear on $H^2(\mathbb{T})$ for every $h \in \mathbb{R}$. -/
theorem linear_erratumNonProjIh (h a b : ℝ) {u w : UnitAddCircle → ℝ}
    (hu : MemPeriodicHs 2 u) (hw : MemPeriodicHs 2 w) :
    erratumNonProjIh h (fun x ↦ a * u x + b * w x) =
      fun x ↦ a * erratumNonProjIh h u x + b * erratumNonProjIh h w x := by
  have hphi_cont : Continuous erratumReversedV := continuous_of_periodicLift (by
    rw [show periodicLift erratumReversedV = cosWave 0 0 1 from by
      ext t; rw [periodicLift_apply, erratumReversedV_coe]; simp [cosWave]]
    exact (contDiff_cosWave 0 0 1).continuous)
  have hphi_bd : ∀ᵐ z ∂(volume : Measure UnitAddCircle), ‖erratumReversedV z‖ ≤ 1 :=
    Eventually.of_forall fun z ↦ by
      obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective z
      rw [erratumReversedV_coe, Real.norm_eq_abs]; exact Real.abs_cos_le_one _
  have hint_eq : ∀ v : UnitAddCircle → ℝ,
      (∫ t in (0 : ℝ)..1, Real.cos (2 * Real.pi * t) *
        periodicIteratedDeriv 2 v (t : UnitAddCircle)) =
      ∫ z : UnitAddCircle, erratumReversedV z * periodicIteratedDeriv 2 v z := fun v ↦ by
    rw [integral_unitAddCircle_eq_intervalIntegral_zero
      (fun z ↦ erratumReversedV z * periodicIteratedDeriv 2 v z)]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [periodicLift_apply, erratumReversedV_coe]
  have hint_u : Integrable (fun z : UnitAddCircle ↦
      erratumReversedV z * periodicIteratedDeriv 2 u z) volume :=
    ((hu.memLp_periodicIteratedDeriv le_rfl).mono_exponent one_le_two |>.integrable le_rfl).bdd_mul
      hphi_cont.aestronglyMeasurable hphi_bd
  have hint_w : Integrable (fun z : UnitAddCircle ↦
      erratumReversedV z * periodicIteratedDeriv 2 w z) volume :=
    ((hw.memLp_periodicIteratedDeriv le_rfl).mono_exponent one_le_two |>.integrable le_rfl).bdd_mul
      hphi_cont.aestronglyMeasurable hphi_bd
  have hae : (fun z : UnitAddCircle ↦ erratumReversedV z *
        periodicIteratedDeriv 2 (fun x ↦ a * u x + b * w x) z) =ᵐ[volume]
      fun z ↦ a * (erratumReversedV z * periodicIteratedDeriv 2 u z) +
        b * (erratumReversedV z * periodicIteratedDeriv 2 w z) :=
    (memPeriodicHs_linearComb_and_ae (s := 2) a b hu hw).2.mono fun z hz ↦ by
      dsimp only; rw [hz]; ring
  have hI : (∫ t in (0 : ℝ)..1, Real.cos (2 * Real.pi * t) *
        periodicIteratedDeriv 2 (fun x ↦ a * u x + b * w x) (t : UnitAddCircle)) =
      a * (∫ t in (0 : ℝ)..1, Real.cos (2 * Real.pi * t) *
        periodicIteratedDeriv 2 u (t : UnitAddCircle)) +
      b * (∫ t in (0 : ℝ)..1, Real.cos (2 * Real.pi * t) *
        periodicIteratedDeriv 2 w (t : UnitAddCircle)) := by
    rw [hint_eq, hint_eq u, hint_eq w, integral_congr_ae hae,
      integral_add (hint_u.const_mul a) (hint_w.const_mul b),
      integral_const_mul, integral_const_mul]
  ext x; simp only [erratumNonProjIh_def, hI]; ring

/-- Smooth 1-periodic test function $v(x) = 1 - 10^{-4}\cos(2\pi x)$ on `UnitAddCircle`. -/
noncomputable def erratumNonProjV : UnitAddCircle → ℝ :=
  Function.Periodic.lift (periodic_cosWave 0 1 (-(1 / 10000 : ℝ)))

@[simp]
theorem erratumNonProjV_coe (x : ℝ) :
    erratumNonProjV (x : UnitAddCircle) = 1 - (1 / 10000 : ℝ) * Real.cos (2 * Real.pi * x) := by
  rw [erratumNonProjV, Function.Periodic.lift_coe]; simp [cosWave, sub_eq_add_neg]

/-- Counterexample demonstrating that omitting `IsHsProjection` causes `\label{2-2}`, and
`\label{lem:w}` to fail simultaneously even when `(P1)`, `(P2)`,
and $H^2(\mathbb{T})$-linearity hold. -/
theorem erratum_missing_projection_lemma_2 :
    ∃ (Ih : (UnitAddCircle → ℝ) → (UnitAddCircle → ℝ)) (h dt CΔ1 Cs : ℝ)
      (v : UnitAddCircle → ℝ),
      h ∈ Ioo 0 1 ∧ dt ∈ Ioo 0 1 ∧ 0 < CΔ1 ∧ h ^ (2 * 2) / dt ≤ CΔ1 ∧ 0 < Cs ∧
      (∀ w : UnitAddCircle → ℝ, MemPeriodicHs 2 w → MemPeriodicHs 2 (Ih w)) ∧
      (∀ (a b : ℝ) (u w : UnitAddCircle → ℝ), MemPeriodicHs 2 u → MemPeriodicHs 2 w →
        Ih (fun x ↦ a * u x + b * w x) = fun x ↦ a * Ih u x + b * Ih w x) ∧
      HasOrthogonalSeminorm 2 Ih ∧ HasL2InterpBound 2 h Cs Ih ∧ MemPeriodicHs 2 v ∧
      ¬ (lpNormT 2 (fun x ↦ v x - Ih v x) ≤
          Cs * h ^ 2 * sobolevSeminormT 2 2 (fun x ↦ v x - Ih v x)) ∧
      ¬ (hsStarNorm 2 (Ih v) ≤ (1 + Cs ^ 2 * CΔ1 * dt) * hsStarNorm 2 v) ∧
      ¬ (hsWeightedNorm 2 h dt (Ih v) ≤ (1 + Cs ^ 2 * dt) * hsWeightedNorm 2 h dt v) := by
  set δ : ℝ := 1 / 10000; set h : ℝ := 1 / 100; set dt : ℝ := 1 / 10 ^ 9; set CΔ1 : ℝ := 10
  set c : ℝ := h ^ 2 * 2 * Real.pi ^ 2 * δ
  have hh01 : h ∈ Ioo 0 1 := ⟨by dsimp [h]; norm_num, by dsimp [h]; norm_num⟩
  have hdt01 : dt ∈ Ioo 0 1 := ⟨by dsimp [dt]; norm_num, by dsimp [dt]; norm_num⟩
  have hlift_v : periodicLift erratumNonProjV = cosWave 0 1 (-δ) := by
    ext x; rw [periodicLift_apply, erratumNonProjV_coe]; simp [cosWave, δ, sub_eq_add_neg]
  have hv_hs := memPeriodicHs_two_of_contDiff (hlift_v ▸ contDiff_cosWave 0 1 (-δ))
  have hc_fun : (fun t : ℝ ↦ Real.cos (2 * Real.pi * t) *
      periodicIteratedDeriv 2 erratumNonProjV (t : UnitAddCircle)) =
      fun t ↦ 4 * Real.pi ^ 2 * δ * (Real.cos (2 * Real.pi * ((0 + 1 : ℕ) : ℝ) * t)) ^ 2 := by
    ext t; rw [periodicIteratedDeriv_coe, hlift_v, iteratedDeriv_two_cosWave]; simp [cosWave]; ring
  have hc_val : h ^ 2 * ∫ t in (0 : ℝ)..1, Real.cos (2 * Real.pi * t) *
      periodicIteratedDeriv 2 erratumNonProjV (t : UnitAddCircle) = c := by
    rw [hc_fun, intervalIntegral.integral_const_mul, integral_cos_two_pi_mul_sq 0]; dsimp [c]; ring
  have hc_pos : 0 < c := by dsimp only [c, h, δ]; positivity
  have hc_gt : (18 : ℝ) / 10 ^ 8 < c := by dsimp only [c, h, δ]; nlinarith [Real.pi_gt_three]
  have hIh_eq : erratumNonProjIh h erratumNonProjV = fun x ↦ erratumNonProjV x + c :=
    funext fun _ ↦ by rw [erratumNonProjIh_def, hc_val]
  have hfail_a : ¬ (lpNormT 2 (fun x ↦ erratumNonProjV x - erratumNonProjIh h erratumNonProjV x) ≤
      1 * h ^ 2 * sobolevSeminormT 2 2
        (fun x ↦ erratumNonProjV x - erratumNonProjIh h erratumNonProjV x)) := by
    rw [show (fun x ↦ erratumNonProjV x - erratumNonProjIh h erratumNonProjV x) = fun _ ↦ -c from
        funext fun _ ↦ by rw [hIh_eq]; ring, lpNormT_const two_ne_zero (-c), abs_neg,
      abs_of_pos hc_pos, sobolevSeminormT_const (by norm_num) 2 (-c), mul_zero]; linarith
  have hlift_Iv : periodicLift (erratumNonProjIh h erratumNonProjV) = cosWave 0 (1 + c) (-δ) := by
    ext x; rw [hIh_eq, periodicLift_apply, erratumNonProjV_coe]; simp [cosWave, δ]; ring
  have hl2_v : lpNormT 2 erratumNonProjV ^ 2 = 1 + δ ^ 2 / 2 := by
    rw [lpNormT_two_sq_cosWave 0 1 (-δ) hlift_v]; ring
  have hl2_Iv : lpNormT 2 (erratumNonProjIh h erratumNonProjV) ^ 2 = (1 + c) ^ 2 + δ ^ 2 / 2 := by
    rw [lpNormT_two_sq_cosWave 0 (1 + c) (-δ) hlift_Iv]; ring
  have hsem_v : sobolevSeminormT 2 2 erratumNonProjV ^ 2 = 8 * Real.pi ^ 4 * δ ^ 2 := by
    rw [sobolevSeminormT_two_sq_cosWave 0 1 (-δ) hlift_v]; push_cast; ring
  have hsem_Iv : sobolevSeminormT 2 2 (erratumNonProjIh h erratumNonProjV) =
      sobolevSeminormT 2 2 erratumNonProjV := by
    rw [hIh_eq, sobolevSeminormT_def, sobolevSeminormT_def, periodicIteratedDeriv_two_add_const]
  have hpi4 : Real.pi ^ 4 < 4 ^ 4 := pow_lt_pow_left₀ Real.pi_lt_four Real.pi_pos.le (by norm_num)
  have hV2_lt : 1 + δ ^ 2 / 2 + 8 * Real.pi ^ 4 * δ ^ 2 < 2 := by dsimp only [δ]; nlinarith
  have hW2_lt : 1 + δ ^ 2 / 2 + h ^ (2 * 2) / dt * (8 * Real.pi ^ 4 * δ ^ 2) < 2 := by
    rw [show h ^ (2 * 2) / dt = 10 by dsimp only [h, dt]; norm_num]; dsimp only [δ]; nlinarith
  have hfail_b : ¬ (hsStarNorm 2 (erratumNonProjIh h erratumNonProjV) ≤
      (1 + (1 : ℝ) ^ 2 * CΔ1 * dt) * hsStarNorm 2 erratumNonProjV) := fun hle ↦ by
    have hsq := pow_le_pow_left₀ (hsStarNorm_nonneg 2 _) hle 2
    rw [mul_pow, hsStarNorm_sq, hsStarNorm_sq, hl2_Iv, hl2_v, hsem_Iv, hsem_v] at hsq
    have hcoef : (1 + (1 : ℝ) ^ 2 * CΔ1 * dt) ^ 2 - 1 < 3 / 10 ^ 8 := by dsimp [CΔ1, dt]; norm_num
    nlinarith [sq_pos_of_pos hc_pos]
  have hfail_c : ¬ (hsWeightedNorm 2 h dt (erratumNonProjIh h erratumNonProjV) ≤
      (1 + (1 : ℝ) ^ 2 * dt) * hsWeightedNorm 2 h dt erratumNonProjV) := fun hle ↦ by
    have hsq := pow_le_pow_left₀ (hsWeightedNorm_nonneg 2 h dt _) hle 2
    rw [mul_pow, hsWeightedNorm_sq 2 hh01.1.le hdt01.1, hsWeightedNorm_sq 2 hh01.1.le hdt01.1,
      hl2_Iv, hl2_v, hsem_Iv, hsem_v] at hsq
    have hcoef : (1 + (1 : ℝ) ^ 2 * dt) ^ 2 - 1 < 3 / 10 ^ 9 := by dsimp only [dt]; norm_num
    nlinarith [sq_pos_of_pos hc_pos]
  exact ⟨erratumNonProjIh h, h, dt, CΔ1, 1, erratumNonProjV, hh01, hdt01,
    by dsimp [CΔ1]; norm_num, by dsimp [h, dt, CΔ1]; norm_num, zero_lt_one,
    fun _ hw ↦ memPeriodicHs_erratumNonProjIh h hw,
    fun a b _ _ hu hw ↦ linear_erratumNonProjIh h a b hu hw,
    hasOrthogonalSeminorm_erratumNonProjIh h, hasL2InterpBound_erratumNonProjIh h,
    hv_hs, hfail_a, hfail_b, hfail_c⟩

/-! ### 4. Counterexample 3: Printed `\label{dSL-V-Hermite}` Numerator Index -/

/-- Uniform 2-cell periodic mesh ($h = 1 / 2$) for the Hermite grid-equation counterexample. -/
noncomputable def erratumHermiteMesh : PeriodicMesh 2 := uniformPeriodicMesh 2 (by norm_num)

/-- Cubic periodic Hermite interpolation operator on `erratumHermiteMesh`. -/
noncomputable def erratumHermiteIh : (UnitAddCircle → ℝ) → (UnitAddCircle → ℝ) :=
  periodicHermiteInterp erratumHermiteMesh 2

private theorem erratumHermiteMesh_meshSize : erratumHermiteMesh.meshSize = 1 / 2 := by
  dsimp [erratumHermiteMesh]; rw [meshSize_uniformPeriodicMesh]; norm_num

private theorem erratumHermiteMesh_node_one : erratumHermiteMesh.nodes 1 = 1 / 2 := by
  have hc0 := erratumHermiteMesh.cellLen_le_meshSize ⟨0, by norm_num⟩
  have hc1 := erratumHermiteMesh.cellLen_le_meshSize ⟨1, by norm_num⟩
  rw [erratumHermiteMesh_meshSize, PeriodicMesh.cellLen_def] at hc0 hc1
  have := erratumHermiteMesh.nodes_zero; have := erratumHermiteMesh.nodes_last
  change erratumHermiteMesh.nodes 1 - erratumHermiteMesh.nodes 0 ≤ 1 / 2 at hc0
  change erratumHermiteMesh.nodes 2 - erratumHermiteMesh.nodes 1 ≤ 1 / 2 at hc1
  rw [show (2 : Fin 3) = Fin.last 2 from rfl] at hc1; linarith

private noncomputable def sinWave (x : ℝ) : ℝ := Real.sin (2 * Real.pi * x)

private theorem periodic_sinWave : Function.Periodic sinWave 1 := fun x ↦ by
  dsimp [sinWave]
  rw [show 2 * Real.pi * (x + 1) = 2 * Real.pi * x + 2 * Real.pi by ring, Real.sin_add_two_pi]

/-- Smooth 1-periodic profile $u_{\mathrm{prev}}(x) = \sin(2\pi x)$ on $\mathbb{T}$. -/
noncomputable def erratumGridU : UnitAddCircle → ℝ := Function.Periodic.lift periodic_sinWave

@[simp]
theorem erratumGridU_coe (x : ℝ) :
    erratumGridU (x : UnitAddCircle) = Real.sin (2 * Real.pi * x) := by
  rw [erratumGridU, Function.Periodic.lift_coe]; rfl

private theorem periodicLift_erratumGridU : periodicLift erratumGridU = sinWave := by
  ext x; rw [periodicLift_apply, erratumGridU_coe]; rfl

private theorem deriv_periodicLift_erratumGridU :
    deriv (periodicLift erratumGridU) = fun x ↦ 2 * Real.pi * Real.cos (2 * Real.pi * x) := by
  rw [periodicLift_erratumGridU]
  exact funext fun x ↦ (hasDerivAt_eq (((hasDerivAt_id x).const_mul (2 * Real.pi)).sin)
    (fun _ ↦ by simp [sinWave]) (by simp only [id_eq]; ring)).deriv

private theorem memWInftyR_sin : MemWInftyR 2 Real.sin ∧ wInftySeminormR 1 Real.sin ≤ 1 := by
  have hd1 : iteratedDeriv 1 Real.sin = Real.cos := by
    rw [iteratedDeriv_one]; exact funext fun y ↦ (Real.hasDerivAt_sin y).deriv
  have hd2 : iteratedDeriv 2 Real.sin = fun y ↦ -Real.sin y := funext fun y ↦ by
    rw [iteratedDeriv_succ, hd1]; exact (Real.hasDerivAt_cos y).deriv
  have hm0 := wInftySeminormR_le_of_forall_le (k := 0) (f := Real.sin) (C := 1)
    zero_le_one Real.continuous_sin
    fun y ↦ by simpa [iteratedDeriv_zero] using Real.abs_sin_le_one y
  have hm1 := wInftySeminormR_le_of_forall_le (k := 1) (f := Real.sin) (C := 1)
    zero_le_one (hd1 ▸ Real.continuous_cos) (hd1 ▸ Real.abs_cos_le_one)
  have hm2 := wInftySeminormR_le_of_forall_le (k := 2) (f := Real.sin) (C := 1)
    zero_le_one (by rw [hd2]; exact Real.continuous_sin.neg)
    fun y ↦ by rw [hd2, abs_neg]; exact Real.abs_sin_le_one y
  refine ⟨(memWInftyR_succ_iff 1 Real.sin).mpr ⟨Real.contDiff_sin, fun _ _ _ ↦ by
    rw [hd1]; exact (Real.contDiff_cos : ContDiff ℝ 1 Real.cos).contDiffOn
      |>.absolutelyContinuousOnInterval,
    fun k hk ↦ by interval_cases k <;> [exact hm0.1; exact hm1.1; exact hm2.1]⟩, hm1.2⟩

private theorem memPeriodicHs_erratumGridU :
    MemPeriodicHs 2 erratumGridU ∧ MemPeriodicWInfty 1 erratumGridU ∧
      wInftyNormT 1 erratumGridU ≤ 2 * Real.pi := by
  have hcd : ContDiff ℝ ∞ sinWave := Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)
  have hd : deriv (periodicLift erratumGridU) =
      fun x ↦ 2 * Real.pi * Real.cos (2 * Real.pi * x) := deriv_periodicLift_erratumGridU
  have hm1 : MemLp (periodicIteratedDeriv 1 erratumGridU) ∞ (volume : Measure UnitAddCircle) := by
    refine memLp_top_of_bound (continuous_periodicIteratedDeriv_of_contDiff le_rfl
      (periodicLift_erratumGridU ▸ hcd.of_le (by simp))).aestronglyMeasurable
      (2 * Real.pi) (Eventually.of_forall fun z ↦ ?_)
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
    rw [Real.norm_eq_abs, periodicIteratedDeriv_coe, iteratedDeriv_one, hd, abs_mul,
      abs_of_pos (mul_pos two_pos Real.pi_pos)]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
  have hw0 : sobolevSeminormT 0 ∞ erratumGridU ≤ 2 * Real.pi := by
    rw [sobolevSeminormT_zero]
    refine lpNormT_top_le_of_forall_le (by positivity) fun z ↦ ?_
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
    rw [erratumGridU_coe]
    exact (Real.abs_sin_le_one _).trans (by linarith [Real.pi_gt_three])
  have hw1 : sobolevSeminormT 1 ∞ erratumGridU ≤ 2 * Real.pi := by
    rw [sobolevSeminormT_def]
    refine lpNormT_top_le_of_forall_le (by positivity) fun z ↦ ?_
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
    rw [periodicIteratedDeriv_coe, iteratedDeriv_one, hd, abs_mul,
      abs_of_pos (mul_pos two_pos Real.pi_pos)]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
  refine ⟨memPeriodicHs_two_of_contDiff (periodicLift_erratumGridU ▸ hcd),
    (memPeriodicWInfty_succ_iff 0 erratumGridU).mpr ⟨(periodicLift_erratumGridU ▸ hcd).of_le
      (by simp), fun _ _ _ ↦ (periodicLift_erratumGridU ▸ hcd.of_le (by simp)).contDiffOn
        |>.absolutelyContinuousOnInterval, hm1⟩, ?_⟩
  rw [wInftyNormT_def]; apply Finset.sup'_le; intro k hk
  rw [Finset.mem_range] at hk; interval_cases k <;> [exact hw0; exact hw1]

private theorem erratum_poly_mul_sq_natDegree_le (a b c : ℝ[X])
    (ha : a.natDegree = 0) (hb : b.natDegree ≤ 1) (hc : c.natDegree ≤ 1) :
    (a * b * c ^ 2).natDegree ≤ 3 := by
  have h1 : (a * b).natDegree ≤ 1 := (natDegree_mul_le).trans (by omega)
  have h2 : (c ^ 2).natDegree ≤ 2 :=
    (natDegree_pow_le).trans ((Nat.mul_le_mul_left 2 hc).trans (by decide))
  exact (natDegree_mul_le).trans (by omega)

private theorem erratum_poly_sq_mul_natDegree_le (a b c : ℝ[X])
    (ha : a.natDegree = 0) (hb : b.natDegree ≤ 1) (hc : c.natDegree ≤ 1) :
    (a * b ^ 2 * c).natDegree ≤ 3 := by
  have h1 : (b ^ 2).natDegree ≤ 2 :=
    (natDegree_pow_le).trans ((Nat.mul_le_mul_left 2 hb).trans (by decide))
  have h2 : (a * b ^ 2).natDegree ≤ 2 := (natDegree_mul_le).trans (by omega)
  exact (natDegree_mul_le).trans (by omega)

private noncomputable def erratumHermiteCell0Poly (v₀ v₁ : ℝ) : ℝ[X] :=
  C v₁ * X * (1 - C 2 * X) ^ 2 + C (2 * v₀) * X ^ 2 * (C 2 * X - 1)

private noncomputable def erratumHermiteCell1Poly (v₀ v₁ : ℝ) : ℝ[X] :=
  C v₁ * (X - 1) * (C 2 * X - 1) ^ 2 + C (2 * v₀) * (X - 1) ^ 2 * (C 2 * X - 1)

private theorem erratumHermiteCell0Poly_natDegree_le (v₀ v₁ : ℝ) :
    (erratumHermiteCell0Poly v₀ v₁).natDegree ≤ 3 := by
  have h1s : (1 - C (2 : ℝ) * X).natDegree ≤ 1 :=
    (natDegree_sub_le _ _).trans (max_le (natDegree_one (R := ℝ) ▸ zero_le_one)
      ((natDegree_C_mul_le (2 : ℝ) X).trans natDegree_X_le))
  have h2s : (C (2 : ℝ) * X - 1).natDegree ≤ 1 :=
    (natDegree_sub_le _ _).trans (max_le ((natDegree_C_mul_le (2 : ℝ) X).trans natDegree_X_le)
      (natDegree_one (R := ℝ) ▸ zero_le_one))
  exact (natDegree_add_le _ _).trans (max_le
    (erratum_poly_mul_sq_natDegree_le (C v₁) X (1 - C 2 * X) (natDegree_C v₁)
      (natDegree_X_le (R := ℝ)) h1s)
    (erratum_poly_sq_mul_natDegree_le (C (2 * v₀)) X (C 2 * X - 1) (natDegree_C (2 * v₀))
      (natDegree_X_le (R := ℝ)) h2s))

private theorem erratumHermiteCell1Poly_natDegree_le (v₀ v₁ : ℝ) :
    (erratumHermiteCell1Poly v₀ v₁).natDegree ≤ 3 := by
  have hxs : ((X : ℝ[X]) - 1).natDegree ≤ 1 :=
    (natDegree_sub_le _ _).trans (max_le (natDegree_X_le (R := ℝ))
      (natDegree_one (R := ℝ) ▸ zero_le_one))
  have h2s : (C (2 : ℝ) * X - 1).natDegree ≤ 1 :=
    (natDegree_sub_le _ _).trans (max_le ((natDegree_C_mul_le (2 : ℝ) X).trans natDegree_X_le)
      (natDegree_one (R := ℝ) ▸ zero_le_one))
  exact (natDegree_add_le _ _).trans (max_le
    (erratum_poly_mul_sq_natDegree_le (C v₁) (X - 1) (C 2 * X - 1) (natDegree_C v₁) hxs h2s)
    (erratum_poly_sq_mul_natDegree_le (C (2 * v₀)) (X - 1) (C 2 * X - 1) (natDegree_C (2 * v₀))
      hxs h2s))

private theorem erratumHermiteCell0Poly_eval (v₀ v₁ : ℝ) :
    (erratumHermiteCell0Poly v₀ v₁).eval 0 = 0 ∧
      (erratumHermiteCell0Poly v₀ v₁).eval (1 / 2) = 0 ∧
      (derivative (erratumHermiteCell0Poly v₀ v₁)).eval 0 = v₁ ∧
      (derivative (erratumHermiteCell0Poly v₀ v₁)).eval (1 / 2) = v₀ := by
  dsimp [erratumHermiteCell0Poly]
  refine ⟨by simp, by simp, by simp [derivative_mul, derivative_pow],
    by simp [derivative_mul, derivative_pow]; ring⟩

private theorem erratumHermiteCell1Poly_eval (v₀ v₁ : ℝ) :
    (erratumHermiteCell1Poly v₀ v₁).eval (1 / 2) = 0 ∧
      (erratumHermiteCell1Poly v₀ v₁).eval 1 = 0 ∧
      (derivative (erratumHermiteCell1Poly v₀ v₁)).eval (1 / 2) = v₀ ∧
      (derivative (erratumHermiteCell1Poly v₀ v₁)).eval 1 = v₁ := by
  dsimp [erratumHermiteCell1Poly]
  refine ⟨by simp, by simp, by simp [derivative_mul, derivative_pow]; ring,
    by simp [derivative_mul, derivative_pow]; ring⟩

private theorem erratumHermiteCell0Poly_deriv_one_sixth (v₀ v₁ : ℝ) :
    (derivative (erratumHermiteCell0Poly v₀ v₁)).eval (1 / 6) = -(1 / 3 : ℝ) * v₀ := by
  dsimp [erratumHermiteCell0Poly]; simp [derivative_mul, derivative_pow]; ring

private theorem erratumHermiteCell1Poly_deriv_five_sixths (v₀ v₁ : ℝ) :
    (derivative (erratumHermiteCell1Poly v₀ v₁)).eval (5 / 6) = -(1 / 3 : ℝ) * v₀ := by
  dsimp [erratumHermiteCell1Poly]; simp [derivative_mul, derivative_pow]; ring

private theorem erratumHermiteCell_compat (v₀ v₁ : ℝ) :
    IsPeriodicCompatiblePoly erratumHermiteMesh 1 3
      ![erratumHermiteCell0Poly v₀ v₁, erratumHermiteCell1Poly v₀ v₁] := by
  have hp₀_deg := erratumHermiteCell0Poly_natDegree_le v₀ v₁
  have hp₁_deg := erratumHermiteCell1Poly_natDegree_le v₀ v₁
  have hp₀_val := erratumHermiteCell0Poly_eval v₀ v₁
  have hp₁_val := erratumHermiteCell1Poly_eval v₀ v₁
  rw [isPeriodicCompatiblePoly_iff]
  refine ⟨fun i ↦ by fin_cases i <;> [exact hp₀_deg; exact hp₁_deg], fun m₁ m₂ hm j hj ↦ ?_,
    fun j hj ↦ ?_⟩
  · rcases (show m₁ = 0 ∧ m₂ = 1 from by fin_cases m₁ <;> fin_cases m₂ <;> omega) with
      ⟨rfl, rfl⟩
    change (derivative^[j] (erratumHermiteCell0Poly v₀ v₁)).eval
        (erratumHermiteMesh.nodes 1) =
      (derivative^[j] (erratumHermiteCell1Poly v₀ v₁)).eval (erratumHermiteMesh.nodes 1)
    rw [erratumHermiteMesh_node_one]; interval_cases j <;>
      simp only [Function.iterate_zero, Function.iterate_one, id_eq, hp₀_val, hp₁_val]
  · change (derivative^[j] (erratumHermiteCell1Poly v₀ v₁)).eval 1 =
      (derivative^[j] (erratumHermiteCell0Poly v₀ v₁)).eval 0
    interval_cases j <;>
      simp only [Function.iterate_zero, Function.iterate_one, id_eq, hp₀_val, hp₁_val]

private theorem erratumHermiteCellDeriv_compat (v₀ v₁ : ℝ) :
    IsPeriodicCompatiblePoly erratumHermiteMesh 0 3
      (fun i ↦ derivative (![erratumHermiteCell0Poly v₀ v₁, erratumHermiteCell1Poly v₀ v₁] i)) := by
  have hp₀_deg := erratumHermiteCell0Poly_natDegree_le v₀ v₁
  have hp₁_deg := erratumHermiteCell1Poly_natDegree_le v₀ v₁
  have hp₀_val := erratumHermiteCell0Poly_eval v₀ v₁
  have hp₁_val := erratumHermiteCell1Poly_eval v₀ v₁
  rw [isPeriodicCompatiblePoly_iff]
  refine ⟨fun i ↦ (natDegree_derivative_le _).trans ((Nat.sub_le _ 1).trans (by
      fin_cases i <;> [exact hp₀_deg; exact hp₁_deg])),
    fun m₁ m₂ hm j hj ↦ ?_, fun j hj ↦ ?_⟩
  · rcases (show m₁ = 0 ∧ m₂ = 1 from by fin_cases m₁ <;> fin_cases m₂ <;> omega) with
      ⟨rfl, rfl⟩
    interval_cases j
    change (derivative (erratumHermiteCell0Poly v₀ v₁)).eval (erratumHermiteMesh.nodes 1) =
      (derivative (erratumHermiteCell1Poly v₀ v₁)).eval (erratumHermiteMesh.nodes 1)
    rw [erratumHermiteMesh_node_one, hp₀_val.2.2.2, hp₁_val.2.2.1]
  · interval_cases j
    change (derivative (erratumHermiteCell1Poly v₀ v₁)).eval 1 =
      (derivative (erratumHermiteCell0Poly v₀ v₁)).eval 0
    rw [hp₁_val.2.2.2, hp₀_val.2.2.1]

private noncomputable def erratumGridUPrev : UnitAddCircle → ℝ :=
  erratumHermiteIh erratumGridU

private theorem erratumGridUPrev_spec :
    MemPiecewisePolySpace erratumHermiteMesh 1 3 erratumGridUPrev ∧
      MemPeriodicHs 2 erratumGridUPrev ∧
      periodicHermiteInterp erratumHermiteMesh 2 erratumGridUPrev = erratumGridUPrev ∧
      MemPeriodicWInfty 1 erratumGridUPrev ∧
      wInftyNormT 1 erratumGridUPrev ≤ 2 * Real.pi ∧
      (∀ x ∈ erratumHermiteMesh.cell 0,
        erratumGridUPrev (x : UnitAddCircle) = 2 * Real.pi * x * (1 - 2 * x) ∧
        periodicDeriv erratumGridUPrev (x : UnitAddCircle) = 2 * Real.pi * (1 - 4 * x)) ∧
      (∀ x ∈ erratumHermiteMesh.cell 1,
        erratumGridUPrev (x : UnitAddCircle) = 2 * Real.pi * (x - 1) * (2 * x - 1) ∧
        periodicDeriv erratumGridUPrev (x : UnitAddCircle) = 2 * Real.pi * (4 * x - 3)) := by
  obtain ⟨hU_hs, _, _⟩ := memPeriodicHs_erratumGridU
  let p₀ : ℝ[X] := erratumHermiteCell0Poly (-2 * Real.pi) (2 * Real.pi)
  let p₁ : ℝ[X] := erratumHermiteCell1Poly (-2 * Real.pi) (2 * Real.pi)
  let P : Fin 2 → ℝ[X] := ![p₀, p₁]
  have hp₀_val := erratumHermiteCell0Poly_eval (-2 * Real.pi) (2 * Real.pi)
  have hp₁_val := erratumHermiteCell1Poly_eval (-2 * Real.pi) (2 * Real.pi)
  have hP_compat : IsPeriodicCompatiblePoly erratumHermiteMesh 1 3 P :=
    erratumHermiteCell_compat (-2 * Real.pi) (2 * Real.pi)
  let c := periodicGluePoly erratumHermiteMesh P
  have hc_mem := memPiecewisePolySpace_periodicGluePoly erratumHermiteMesh hP_compat
  have hgp0 : erratumHermiteMesh.gridPoint 0 = ((1 / 2 : ℝ) : UnitAddCircle) := by
    rw [erratumHermiteMesh.gridPoint_def]; exact congrArg _ erratumHermiteMesh_node_one
  have hgp1 : erratumHermiteMesh.gridPoint 1 = ((1 : ℝ) : UnitAddCircle) := by
    rw [erratumHermiteMesh.gridPoint_def]
    exact congrArg _ (show erratumHermiteMesh.nodes (1 : Fin 2).succ = 1 from
      erratumHermiteMesh.nodes_last)
  have hU_cd : ContDiff ℝ (2 - 1 : ℕ) (periodicLift erratumGridU) := by
    simpa using ((memPeriodicHs_succ_iff 1 erratumGridU).mp hU_hs).1
  have hc_nod : ∀ (i : Fin 2) (k : ℕ), k < 2 →
      periodicIteratedDeriv k c (erratumHermiteMesh.gridPoint i) =
        periodicIteratedDeriv k erratumGridU (erratumHermiteMesh.gridPoint i) := by
    intro i k hk
    have hcd_c := ((memPiecewisePolySpace_iff erratumHermiteMesh 1 3 c).mp hc_mem.1).1
    rcases (show i = 0 ∨ i = 1 from by fin_cases i <;> [exact Or.inl rfl; exact Or.inr rfl]) with
      rfl | rfl
    · have h0m : erratumHermiteMesh.nodes (0 : Fin 2).succ ∈ erratumHermiteMesh.cell 0 := by
        rw [PeriodicMesh.cell_def]; exact ⟨(erratumHermiteMesh.strictMono
          ((0 : Fin 2).castSucc_lt_succ)).le, le_rfl⟩
      nth_rw 1 [erratumHermiteMesh.gridPoint_def]
      rw [periodicIteratedDeriv_coe,
        (iteratedDeriv_eq_of_memPiecewisePolySpace hcd_c (fun x hx ↦
          periodicLift_periodicGluePoly_eq_eval erratumHermiteMesh hP_compat 0 hx)).2
          k (by omega) _ h0m, show (0 : Fin 2).succ = 1 from rfl, erratumHermiteMesh_node_one,
        hgp0]
      interval_cases k
      · simp only [Function.iterate_zero, id_eq, periodicIteratedDeriv_zero]
        rw [show (P 0).eval (1 / 2) = 0 from hp₀_val.2.1, erratumGridU_coe,
          show 2 * Real.pi * (1 / 2 : ℝ) = Real.pi by ring, Real.sin_pi]
      · simp only [Function.iterate_one, ← periodicDeriv_def]
        rw [show (derivative (P 0)).eval (1 / 2) = -2 * Real.pi from hp₀_val.2.2.2,
          periodicDeriv_coe, deriv_periodicLift_erratumGridU]
        dsimp only; rw [show 2 * Real.pi * (1 / 2 : ℝ) = Real.pi by ring, Real.cos_pi]; ring
    · have h1m : erratumHermiteMesh.nodes (1 : Fin 2).succ ∈ erratumHermiteMesh.cell 1 := by
        rw [PeriodicMesh.cell_def]; exact ⟨(erratumHermiteMesh.strictMono
          ((1 : Fin 2).castSucc_lt_succ)).le, le_rfl⟩
      nth_rw 1 [erratumHermiteMesh.gridPoint_def]
      rw [periodicIteratedDeriv_coe,
        (iteratedDeriv_eq_of_memPiecewisePolySpace hcd_c (fun x hx ↦
          periodicLift_periodicGluePoly_eq_eval erratumHermiteMesh hP_compat 1 hx)).2
          k (by omega) _ h1m, show erratumHermiteMesh.nodes (1 : Fin 2).succ = 1 from
          erratumHermiteMesh.nodes_last, hgp1]
      interval_cases k
      · simp only [Function.iterate_zero, id_eq, periodicIteratedDeriv_zero]
        rw [show (P 1).eval 1 = 0 from hp₁_val.2.1, erratumGridU_coe, mul_one, Real.sin_two_pi]
      · simp only [Function.iterate_one, ← periodicDeriv_def]
        rw [show (derivative (P 1)).eval 1 = 2 * Real.pi from hp₁_val.2.2.2,
          periodicDeriv_coe, deriv_periodicLift_erratumGridU]
        dsimp only; rw [mul_one, Real.cos_two_pi]; ring
  let Ih0 (u : UnitAddCircle → ℝ) : UnitAddCircle → ℝ :=
    @ite _ (u = erratumGridU) (Classical.propDecidable _) c (erratumHermiteIh u)
  have hIh0 : IsPeriodicHermiteInterp erratumHermiteMesh 2 Ih0 :=
    (isPeriodicHermiteInterp_iff _ _ _).mpr ⟨by norm_num, fun u hu ↦ by
      by_cases h : u = erratumGridU
      · subst h; simp only [Ih0, ↓reduceIte]; exact ⟨hc_mem.1, hc_nod⟩
      · simp only [Ih0, h, ↓reduceIte]; exact ((isPeriodicHermiteInterp_iff _ _ _).mp
          (isPeriodicHermiteInterp_periodicHermiteInterp erratumHermiteMesh (by norm_num))).2 u hu⟩
  have hUPrev_eq : erratumGridUPrev = c := by
    unfold erratumGridUPrev erratumHermiteIh
    simpa [Ih0] using (periodicHermiteInterp_unique erratumHermiteMesh hIh0 hU_cd).symm
  have hpoly : MemPiecewisePolySpace erratumHermiteMesh 1 3 erratumGridUPrev :=
    hUPrev_eq ▸ hc_mem.1
  have hhs : MemPeriodicHs 2 erratumGridUPrev :=
    memPeriodicHs_of_memPiecewisePolySpace (by norm_num) hpoly
  have hfix : periodicHermiteInterp erratumHermiteMesh 2 erratumGridUPrev = erratumGridUPrev := by
    unfold erratumGridUPrev erratumHermiteIh
    exact ((isHsProjection_iff 2 (periodicHermiteInterp erratumHermiteMesh 2)).mp
      (isHsProjection_periodicHermiteInterp erratumHermiteMesh (by norm_num))).2.2
      erratumGridU hU_hs
  have hw1 : MemPeriodicWInfty 1 erratumGridUPrev := hhs.memPeriodicWInfty_pred (by norm_num)
  have hP'_compat : IsPeriodicCompatiblePoly erratumHermiteMesh 0 3 (fun i ↦ derivative (P i)) :=
    erratumHermiteCellDeriv_compat (-2 * Real.pi) (2 * Real.pi)
  have hd_eq : periodicLift (periodicDeriv erratumGridUPrev) =
      periodicLift (periodicGluePoly erratumHermiteMesh (fun i ↦ derivative (P i))) := by
    rw [periodicDeriv_def, periodicLift_periodicIteratedDeriv, hUPrev_eq]; exact hc_mem.2 1 le_rfl
  have hcell0 : ∀ x ∈ erratumHermiteMesh.cell 0,
      erratumGridUPrev (x : UnitAddCircle) = 2 * Real.pi * x * (1 - 2 * x) ∧
      periodicDeriv erratumGridUPrev (x : UnitAddCircle) = 2 * Real.pi * (1 - 4 * x) :=
    fun x hx ↦ ⟨by
      rw [hUPrev_eq, ← periodicLift_apply c x,
        periodicLift_periodicGluePoly_eq_eval erratumHermiteMesh hP_compat 0 hx]
      dsimp [P, p₀, erratumHermiteCell0Poly]; simp; ring, by
      rw [← periodicLift_apply (periodicDeriv erratumGridUPrev), hd_eq,
        periodicLift_periodicGluePoly_eq_eval erratumHermiteMesh hP'_compat 0 hx]
      dsimp [P, p₀, erratumHermiteCell0Poly]; simp [derivative_mul, derivative_pow]; ring⟩
  have hcell1 : ∀ x ∈ erratumHermiteMesh.cell 1,
      erratumGridUPrev (x : UnitAddCircle) = 2 * Real.pi * (x - 1) * (2 * x - 1) ∧
      periodicDeriv erratumGridUPrev (x : UnitAddCircle) = 2 * Real.pi * (4 * x - 3) :=
    fun x hx ↦ ⟨by
      rw [hUPrev_eq, ← periodicLift_apply c x,
        periodicLift_periodicGluePoly_eq_eval erratumHermiteMesh hP_compat 1 hx]
      dsimp [P, p₁, erratumHermiteCell1Poly]; simp; ring, by
      rw [← periodicLift_apply (periodicDeriv erratumGridUPrev), hd_eq,
        periodicLift_periodicGluePoly_eq_eval erratumHermiteMesh hP'_compat 1 hx]
      dsimp [P, p₁, erratumHermiteCell1Poly]; simp [derivative_mul, derivative_pow]; ring⟩
  have hc0_eq : erratumHermiteMesh.cell 0 = Icc 0 (1 / 2) := by
    rw [PeriodicMesh.cell_def,
      show erratumHermiteMesh.nodes (0 : Fin 2).castSucc = 0 from erratumHermiteMesh.nodes_zero,
      show (0 : Fin 2).succ = 1 from rfl, erratumHermiteMesh_node_one]
  have hc1_eq : erratumHermiteMesh.cell 1 = Icc (1 / 2) 1 := by
    rw [PeriodicMesh.cell_def, show (1 : Fin 2).castSucc = 1 from rfl,
      erratumHermiteMesh_node_one, show erratumHermiteMesh.nodes (1 : Fin 2).succ = 1 from
      erratumHermiteMesh.nodes_last]
  have hex_rep : ∀ z : UnitAddCircle, ∃ t ∈ Icc (0 : ℝ) 1, (t : UnitAddCircle) = z := fun z ↦ by
    obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective z
    refine ⟨r - (⌊r⌋ : ℝ), ⟨sub_nonneg.mpr (Int.floor_le r),
      by linarith [Int.lt_floor_add_one r]⟩, ?_⟩
    exact QuotientAddGroup.eq.mpr ⟨⌊r⌋, by
      change (⌊r⌋ : ℤ) • (1 : ℝ) = -(r - (⌊r⌋ : ℝ)) + r; rw [zsmul_eq_mul, mul_one]; ring⟩
  have hpi_pos : 0 < 2 * Real.pi := by positivity
  have hw0_le : sobolevSeminormT 0 ∞ erratumGridUPrev ≤ 2 * Real.pi := by
    rw [sobolevSeminormT_zero]
    refine lpNormT_top_le_of_forall_le hpi_pos.le fun z ↦ ?_
    obtain ⟨t, ⟨ht_lo, ht_hi⟩, rfl⟩ := hex_rep z
    rcases le_or_gt t (1 / 2) with ht0 | ht1
    · rw [(hcell0 t (hc0_eq ▸ ⟨ht_lo, ht0⟩)).1, abs_mul, abs_mul, abs_of_pos hpi_pos,
        abs_of_nonneg ht_lo, abs_of_nonneg (by linarith : 0 ≤ 1 - 2 * t), mul_assoc]
      have hprod : t * (1 - 2 * t) ≤ 1 := by nlinarith
      exact mul_le_of_le_one_right hpi_pos.le hprod
    · rw [(hcell1 t (hc1_eq ▸ ⟨ht1.le, ht_hi⟩)).1, abs_mul, abs_mul, abs_of_pos hpi_pos,
        abs_of_nonpos (by linarith : t - 1 ≤ 0), abs_of_nonneg (by linarith : 0 ≤ 2 * t - 1),
        mul_assoc]
      have hprod : -(t - 1) * (2 * t - 1) ≤ 1 := by nlinarith
      exact mul_le_of_le_one_right hpi_pos.le hprod
  have hw1_le : sobolevSeminormT 1 ∞ erratumGridUPrev ≤ 2 * Real.pi := by
    rw [sobolevSeminormT_def]
    refine lpNormT_top_le_of_forall_le hpi_pos.le fun z ↦ ?_
    obtain ⟨t, ⟨ht_lo, ht_hi⟩, rfl⟩ := hex_rep z
    rw [← periodicDeriv_def]
    rcases le_or_gt t (1 / 2) with ht0 | ht1
    · rw [(hcell0 t (hc0_eq ▸ ⟨ht_lo, ht0⟩)).2, abs_mul, abs_of_pos hpi_pos]
      exact mul_le_of_le_one_right hpi_pos.le (abs_le.mpr ⟨by linarith, by linarith⟩)
    · rw [(hcell1 t (hc1_eq ▸ ⟨ht1.le, ht_hi⟩)).2, abs_mul, abs_of_pos hpi_pos]
      exact mul_le_of_le_one_right hpi_pos.le (abs_le.mpr ⟨by linarith, by linarith⟩)
  have hwinf_le : wInftyNormT 1 erratumGridUPrev ≤ 2 * Real.pi := by
    rw [wInftyNormT_def]; apply Finset.sup'_le; intro k hk
    rw [Finset.mem_range] at hk; interval_cases k <;> [exact hw0_le; exact hw1_le]
  exact ⟨hpoly, hhs, hfix, hw1, hwinf_le, hcell0, hcell1⟩

/-- Explicit counterexample proving that the printed numerator in `\label{dSL-V-Hermite}`
(`FSL_main.tex` lines 146–147) using $\tilde{U}^n$ fails to agree with the cubic Hermite
semi-Lagrangian nodal slopes $v_m^n = \partial_x u_h^n(x_m)$ given by `\label{SL-V-Hermite}`,
even when `uPrev` lies in $V_h^{1,3}$ and is a fixed point of $\mathcal{I}_h^{\mathrm{H}}$. -/
theorem erratum_hermite_grid_numerator :
    ∃ (Nx : ℕ) (mesh : PeriodicMesh Nx) (ν dt : ℝ) (f : ℝ → ℝ)
      (uPrev : UnitAddCircle → ℝ) (m : Fin Nx),
      0 < ν ∧ 0 < dt ∧ MemWInftyR 2 f ∧ MemPeriodicHs 2 uPrev ∧
      MemPiecewisePolySpace mesh 1 3 uPrev ∧
      periodicHermiteInterp mesh 2 uPrev = uPrev ∧
      dt < advectiveThreshold f (diffusiveStep ν dt uPrev) ∧
      let uCurr := periodicHermiteInterp mesh 2
        (advectiveStep dt f (diffusiveStep ν dt uPrev))
      let um := uCurr (mesh.gridPoint m)
      let vm := periodicDeriv uCurr (mesh.gridPoint m)
      let zMinus := mesh.gridPoint m -
        ((f um * dt + Real.sqrt 2 * Real.sqrt (ν * dt) : ℝ) : UnitAddCircle)
      let zPlus := mesh.gridPoint m -
        ((f um * dt - Real.sqrt 2 * Real.sqrt (ν * dt) : ℝ) : UnitAddCircle)
      let denom := 1 + (dt / 2) * deriv f um *
        (periodicDeriv uPrev zMinus + periodicDeriv uPrev zPlus)
      vm ≠ ((1 / 2 : ℝ) * (periodicDeriv uCurr zMinus + periodicDeriv uCurr zPlus)) / denom := by
  have hSin := memWInftyR_sin
  obtain ⟨hU_poly, hU_hs, hU_fix, hU_w1, hU_le, hcell0_fn, hcell1_fn⟩ := erratumGridUPrev_spec
  have hsqrt : Real.sqrt 2 * Real.sqrt (1 * (1 / 72 : ℝ)) = 1 / 6 := by
    rw [one_mul, ← Real.sqrt_mul zero_le_two, show (2 : ℝ) * (1 / 72) = (1 / 6) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hg_w1 : sobolevSeminormT 1 ∞ (diffusiveStep 1 (1 / 72) erratumGridUPrev) ≤ 2 * Real.pi :=
    (sobolevSeminormT_top_le_wInftyNormT le_rfl _).trans
      ((wInftyNormT_diffusiveStep_le 1 (1 / 72) hU_w1).trans hU_le)
  have hthresh :
      (1 / 72 : ℝ) < advectiveThreshold Real.sin (diffusiveStep 1 (1 / 72) erratumGridUPrev) := by
    rw [lt_advectiveThreshold_iff (by norm_num)]
    refine ⟨by norm_num, ?_⟩
    have hmul := mul_le_mul hSin.2 hg_w1 (sobolevSeminormT_nonneg 1 ∞ _) zero_le_one
    nlinarith [Real.pi_lt_four]
  have hgp0 : erratumHermiteMesh.gridPoint 0 = ((1 / 2 : ℝ) : UnitAddCircle) := by
    rw [erratumHermiteMesh.gridPoint_def]; exact congrArg _ erratumHermiteMesh_node_one
  have hgp1 : erratumHermiteMesh.gridPoint 1 = ((1 : ℝ) : UnitAddCircle) := by
    rw [erratumHermiteMesh.gridPoint_def]
    exact congrArg _ (show erratumHermiteMesh.nodes (1 : Fin 2).succ = 1 from
      erratumHermiteMesh.nodes_last)
  set w := advectiveStep (1 / 72) Real.sin (diffusiveStep 1 (1 / 72) erratumGridUPrev)
  set uCurr := periodicHermiteInterp erratumHermiteMesh 2 w
  set u₀ := uCurr ((1 / 2 : ℝ) : UnitAddCircle)
  set u₁ := uCurr ((1 : ℝ) : UnitAddCircle)
  set v₀ := periodicDeriv uCurr ((1 / 2 : ℝ) : UnitAddCircle)
  set v₁ := periodicDeriv uCurr ((1 : ℝ) : UnitAddCircle)
  have hu₀_eq : periodicHermiteInterp erratumHermiteMesh 2
      (advectiveStep (1 / 72) Real.sin (diffusiveStep 1 (1 / 72) erratumGridUPrev))
      ((1 / 2 : ℝ) : UnitAddCircle) = u₀ := rfl
  have hu₁_eq : periodicHermiteInterp erratumHermiteMesh 2
      (advectiveStep (1 / 72) Real.sin (diffusiveStep 1 (1 / 72) erratumGridUPrev))
      ((1 : ℝ) : UnitAddCircle) = u₁ := rfl
  have hv₀_eq : periodicDeriv (periodicHermiteInterp erratumHermiteMesh 2
      (advectiveStep (1 / 72) Real.sin (diffusiveStep 1 (1 / 72) erratumGridUPrev)))
      ((1 / 2 : ℝ) : UnitAddCircle) = v₀ := rfl
  have hv₁_eq : periodicDeriv (periodicHermiteInterp erratumHermiteMesh 2
      (advectiveStep (1 / 72) Real.sin (diffusiveStep 1 (1 / 72) erratumGridUPrev)))
      ((1 : ℝ) : UnitAddCircle) = v₁ := rfl
  have habs_sin : ∀ y : ℝ, |Real.sin y| ≤ |y| := fun y ↦ by
    simpa [Real.dist_eq] using Real.lipschitzWith_sin.dist_le_mul y 0
  have hcell0 : ∀ t ∈ Icc (0 : ℝ) (1 / 2), t ∈ erratumHermiteMesh.cell 0 := fun t ht ↦ by
    rw [PeriodicMesh.cell_def,
      show erratumHermiteMesh.nodes (0 : Fin 2).castSucc = 0 from erratumHermiteMesh.nodes_zero,
      show (0 : Fin 2).succ = 1 from rfl, erratumHermiteMesh_node_one]; exact ht
  have hcell1 : ∀ t ∈ Icc (1 / 2 : ℝ) 1, t ∈ erratumHermiteMesh.cell 1 := fun t ht ↦ by
    rw [PeriodicMesh.cell_def, show (1 : Fin 2).castSucc = 1 from rfl,
      erratumHermiteMesh_node_one, show erratumHermiteMesh.nodes (1 : Fin 2).succ = 1 from
      erratumHermiteMesh.nodes_last]; exact ht
  have hU_lip : ∀ r s : ℝ, |erratumGridUPrev (r : UnitAddCircle) -
      erratumGridUPrev (s : UnitAddCircle)| ≤ 2 * Real.pi * |r - s| := fun r s ↦ by
    have h := abs_iteratedDeriv_sub_le_wInftySeminormR (k := 0) (s := 1) le_rfl
      (memWInftyR_periodicLift hU_w1) r s
    rw [iteratedDeriv_zero, periodicLift_apply, periodicLift_apply, wInftySeminormR_periodicLift]
      at h
    have hsem : sobolevSeminormT 1 ∞ erratumGridUPrev ≤ 2 * Real.pi :=
      (sobolevSeminormT_top_le_wInftyNormT le_rfl _).trans hU_le
    exact h.trans (mul_le_mul_of_nonneg_right hsem (abs_nonneg _))
  have hU_13 := hcell0_fn (1 / 3) (hcell0 (1 / 3) (by norm_num))
  have hU_23 := hcell1_fn (2 / 3) (hcell1 (2 / 3) (by norm_num))
  have hU_16 := hcell0_fn (1 / 6) (hcell0 (1 / 6) (by norm_num))
  have hU_56 := hcell1_fn (5 / 6) (hcell1 (5 / 6) (by norm_num))
  have hsum_13_23 : erratumGridUPrev ((1 / 3 : ℝ) : UnitAddCircle) +
      erratumGridUPrev ((2 / 3 : ℝ) : UnitAddCircle) = 0 := by
    rw [hU_13.1, hU_23.1]; ring
  have hsum_56_16 : erratumGridUPrev ((5 / 6 : ℝ) : UnitAddCircle) +
      erratumGridUPrev ((1 / 6 : ℝ) : UnitAddCircle) = 0 := by
    rw [hU_56.1, hU_16.1]; ring
  have hg_eq0 := cubicHermite_grid_equations erratumHermiteMesh zero_le_one
    (by norm_num : (0 : ℝ) ≤ 1 / 72) hSin.1 hU_hs hthresh 0
  have hg_eq1 := cubicHermite_grid_equations erratumHermiteMesh zero_le_one
    (by norm_num : (0 : ℝ) ≤ 1 / 72) hSin.1 hU_hs hthresh 1
  have hu₀_zero : u₀ = 0 := by
    have h := hg_eq0.1
    rw [hgp0, hu₀_eq, hsqrt, ← QuotientAddGroup.mk_sub, ← QuotientAddGroup.mk_sub] at h
    set a := (1 / 2 : ℝ) - (Real.sin u₀ * (1 / 72) + 1 / 6)
    set b := (1 / 2 : ℝ) - (Real.sin u₀ * (1 / 72) - 1 / 6)
    have hsub1 : |erratumGridUPrev (a : UnitAddCircle) -
        erratumGridUPrev ((1 / 3 : ℝ) : UnitAddCircle)| ≤ 2 * Real.pi * (|u₀| / 72) := by
      refine (hU_lip a (1 / 3)).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      rw [show a - 1 / 3 = -(Real.sin u₀ / 72) by dsimp [a]; ring, abs_neg, abs_div,
        abs_of_pos (by norm_num : (0 : ℝ) < 72)]
      exact div_le_div_of_nonneg_right (habs_sin u₀) (by norm_num)
    have hsub2 : |erratumGridUPrev (b : UnitAddCircle) -
        erratumGridUPrev ((2 / 3 : ℝ) : UnitAddCircle)| ≤ 2 * Real.pi * (|u₀| / 72) := by
      refine (hU_lip b (2 / 3)).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      rw [show b - 2 / 3 = -(Real.sin u₀ / 72) by dsimp [b]; ring, abs_neg, abs_div,
        abs_of_pos (by norm_num : (0 : ℝ) < 72)]
      exact div_le_div_of_nonneg_right (habs_sin u₀) (by norm_num)
    have hbd : |u₀| ≤ (2 * Real.pi / 72) * |u₀| := by
      have hre : u₀ = (1 / 2 : ℝ) * ((erratumGridUPrev (a : UnitAddCircle) -
          erratumGridUPrev ((1 / 3 : ℝ) : UnitAddCircle)) +
          (erratumGridUPrev (b : UnitAddCircle) -
          erratumGridUPrev ((2 / 3 : ℝ) : UnitAddCircle))) := by linarith
      calc |u₀| = (1 / 2 : ℝ) * |(erratumGridUPrev (a : UnitAddCircle) -
            erratumGridUPrev ((1 / 3 : ℝ) : UnitAddCircle)) +
            (erratumGridUPrev (b : UnitAddCircle) -
            erratumGridUPrev ((2 / 3 : ℝ) : UnitAddCircle))| := by
            nth_rw 1 [hre]; rw [abs_mul, abs_of_pos (by norm_num)]
        _ ≤ (1 / 2 : ℝ) * (|erratumGridUPrev (a : UnitAddCircle) -
            erratumGridUPrev ((1 / 3 : ℝ) : UnitAddCircle)| +
            |erratumGridUPrev (b : UnitAddCircle) -
            erratumGridUPrev ((2 / 3 : ℝ) : UnitAddCircle)|) :=
            mul_le_mul_of_nonneg_left (abs_add_le _ _) (by norm_num)
        _ ≤ (1 / 2 : ℝ) * (2 * Real.pi * (|u₀| / 72) + 2 * Real.pi * (|u₀| / 72)) :=
            mul_le_mul_of_nonneg_left (add_le_add hsub1 hsub2) (by norm_num)
        _ = (2 * Real.pi / 72) * |u₀| := by ring
    have hlt : (2 * Real.pi / 72) * |u₀| ≤ (8 / 72 : ℝ) * |u₀| :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith [Real.pi_lt_four])
        (by norm_num)) (abs_nonneg u₀)
    exact abs_eq_zero.mp (by linarith [abs_nonneg u₀])
  have hu₁_zero : u₁ = 0 := by
    have h := hg_eq1.1
    rw [hgp1, hu₁_eq, hsqrt, ← QuotientAddGroup.mk_sub, ← QuotientAddGroup.mk_sub] at h
    set a := (1 : ℝ) - (Real.sin u₁ * (1 / 72) + 1 / 6)
    set b := (1 : ℝ) - (Real.sin u₁ * (1 / 72) - 1 / 6)
    have hb_eq : (b : UnitAddCircle) = ((1 / 6 - Real.sin u₁ / 72 : ℝ) : UnitAddCircle) := by
      rw [show b = (1 / 6 - Real.sin u₁ / 72) + 1 by dsimp [b]; ring, QuotientAddGroup.mk_add,
        AddCircle.coe_period (1 : ℝ), add_zero]
    have hsub1 : |erratumGridUPrev (a : UnitAddCircle) -
        erratumGridUPrev ((5 / 6 : ℝ) : UnitAddCircle)| ≤ 2 * Real.pi * (|u₁| / 72) := by
      refine (hU_lip a (5 / 6)).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      rw [show a - 5 / 6 = -(Real.sin u₁ / 72) by dsimp [a]; ring, abs_neg, abs_div,
        abs_of_pos (by norm_num : (0 : ℝ) < 72)]
      exact div_le_div_of_nonneg_right (habs_sin u₁) (by norm_num)
    have hsub2 : |erratumGridUPrev (b : UnitAddCircle) -
        erratumGridUPrev ((1 / 6 : ℝ) : UnitAddCircle)| ≤ 2 * Real.pi * (|u₁| / 72) := by
      rw [hb_eq]
      refine (hU_lip (1 / 6 - Real.sin u₁ / 72) (1 / 6)).trans
        (mul_le_mul_of_nonneg_left ?_ (by positivity))
      rw [show (1 / 6 - Real.sin u₁ / 72) - 1 / 6 = -(Real.sin u₁ / 72) by ring, abs_neg,
        abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 72)]
      exact div_le_div_of_nonneg_right (habs_sin u₁) (by norm_num)
    have hbd : |u₁| ≤ (2 * Real.pi / 72) * |u₁| := by
      have hre : u₁ = (1 / 2 : ℝ) * ((erratumGridUPrev (a : UnitAddCircle) -
          erratumGridUPrev ((5 / 6 : ℝ) : UnitAddCircle)) +
          (erratumGridUPrev (b : UnitAddCircle) -
          erratumGridUPrev ((1 / 6 : ℝ) : UnitAddCircle))) := by linarith
      calc |u₁| = (1 / 2 : ℝ) * |(erratumGridUPrev (a : UnitAddCircle) -
            erratumGridUPrev ((5 / 6 : ℝ) : UnitAddCircle)) +
            (erratumGridUPrev (b : UnitAddCircle) -
            erratumGridUPrev ((1 / 6 : ℝ) : UnitAddCircle))| := by
            nth_rw 1 [hre]; rw [abs_mul, abs_of_pos (by norm_num)]
        _ ≤ (1 / 2 : ℝ) * (|erratumGridUPrev (a : UnitAddCircle) -
            erratumGridUPrev ((5 / 6 : ℝ) : UnitAddCircle)| +
            |erratumGridUPrev (b : UnitAddCircle) -
            erratumGridUPrev ((1 / 6 : ℝ) : UnitAddCircle)|) :=
            mul_le_mul_of_nonneg_left (abs_add_le _ _) (by norm_num)
        _ ≤ (1 / 2 : ℝ) * (2 * Real.pi * (|u₁| / 72) + 2 * Real.pi * (|u₁| / 72)) :=
            mul_le_mul_of_nonneg_left (add_le_add hsub1 hsub2) (by norm_num)
        _ = (2 * Real.pi / 72) * |u₁| := by ring
    have hlt : (2 * Real.pi / 72) * |u₁| ≤ (8 / 72 : ℝ) * |u₁| :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith [Real.pi_lt_four])
        (by norm_num)) (abs_nonneg u₁)
    exact abs_eq_zero.mp (by linarith [abs_nonneg u₁])
  have hv₀_val : v₀ = (-(2 * Real.pi / 3)) / (1 - Real.pi / 108) := by
    have h := hg_eq0.2.2.1
    rw [hgp0, hv₀_eq, hu₀_eq, hu₀_zero, Real.sin_zero, zero_mul, zero_add, zero_sub, hsqrt,
      ← QuotientAddGroup.mk_sub, ← QuotientAddGroup.mk_sub,
      show (1 / 2 : ℝ) - 1 / 6 = 1 / 3 by norm_num,
      show (1 / 2 : ℝ) - -(1 / 6 : ℝ) = 2 / 3 by norm_num,
      hU_13.2, hU_23.2, (Real.hasDerivAt_sin 0).deriv, Real.cos_zero] at h
    convert h using 2 <;> ring
  have hv₁_val : v₁ = (2 * Real.pi / 3) / (1 + Real.pi / 108) := by
    have h := hg_eq1.2.2.1
    rw [hgp1, hv₁_eq, hu₁_eq, hu₁_zero, Real.sin_zero, zero_mul, zero_add, zero_sub, hsqrt,
      ← QuotientAddGroup.mk_sub, ← QuotientAddGroup.mk_sub,
      show (1 : ℝ) - 1 / 6 = 5 / 6 by norm_num,
      show (1 : ℝ) - -(1 / 6 : ℝ) = 1 / 6 + 1 by norm_num,
      QuotientAddGroup.mk_add, AddCircle.coe_period (1 : ℝ), add_zero,
      hU_56.2, hU_16.2, (Real.hasDerivAt_sin 0).deriv, Real.cos_zero] at h
    convert h using 2 <;> ring
  let p₀ : ℝ[X] := erratumHermiteCell0Poly v₀ v₁
  let p₁ : ℝ[X] := erratumHermiteCell1Poly v₀ v₁
  let P : Fin 2 → ℝ[X] := ![p₀, p₁]
  have hp₀_val := erratumHermiteCell0Poly_eval v₀ v₁
  have hp₁_val := erratumHermiteCell1Poly_eval v₀ v₁
  have hP_compat : IsPeriodicCompatiblePoly erratumHermiteMesh 1 3 P :=
    erratumHermiteCell_compat v₀ v₁
  let c := periodicGluePoly erratumHermiteMesh P
  have hc_mem := memPiecewisePolySpace_periodicGluePoly erratumHermiteMesh hP_compat
  have hw_cd : ContDiff ℝ (2 - 1 : ℕ) (periodicLift w) := by
    simpa using ((memPeriodicHs_succ_iff 1 w).mp (memPeriodicHs_advectiveStep le_rfl (by norm_num)
      hSin.1 (hU_hs.diffusiveStep 1 (1 / 72)) hthresh)).1
  have hc_nod : ∀ (i : Fin 2) (k : ℕ), k < 2 →
      periodicIteratedDeriv k c (erratumHermiteMesh.gridPoint i) =
        periodicIteratedDeriv k w (erratumHermiteMesh.gridPoint i) := by
    intro i k hk
    have hcd_c := ((memPiecewisePolySpace_iff erratumHermiteMesh 1 3 c).mp hc_mem.1).1
    rw [← show periodicIteratedDeriv k uCurr (erratumHermiteMesh.gridPoint i) =
        periodicIteratedDeriv k w (erratumHermiteMesh.gridPoint i) from
      (((isPeriodicHermiteInterp_iff erratumHermiteMesh 2 _).mp
        (isPeriodicHermiteInterp_periodicHermiteInterp erratumHermiteMesh (by norm_num))).2 w
        hw_cd).2 i k hk]
    rcases (show i = 0 ∨ i = 1 from by fin_cases i <;> [exact Or.inl rfl; exact Or.inr rfl]) with
      rfl | rfl
    · have h0m : erratumHermiteMesh.nodes (0 : Fin 2).succ ∈ erratumHermiteMesh.cell 0 := by
        rw [PeriodicMesh.cell_def]; exact ⟨(erratumHermiteMesh.strictMono
          ((0 : Fin 2).castSucc_lt_succ)).le, le_rfl⟩
      nth_rw 1 [erratumHermiteMesh.gridPoint_def]
      rw [periodicIteratedDeriv_coe,
        (iteratedDeriv_eq_of_memPiecewisePolySpace hcd_c (fun x hx ↦
          periodicLift_periodicGluePoly_eq_eval erratumHermiteMesh hP_compat 0 hx)).2
          k (by omega) _ h0m, show (0 : Fin 2).succ = 1 from rfl, erratumHermiteMesh_node_one]
      interval_cases k
      · simp only [Function.iterate_zero, id_eq, periodicIteratedDeriv_zero]
        rw [show (P 0).eval (1 / 2) = 0 from hp₀_val.2.1, hgp0,
          show uCurr ((1 / 2 : ℝ) : UnitAddCircle) = u₀ from rfl, hu₀_zero]
      · simp only [Function.iterate_one, ← periodicDeriv_def]
        rw [show (derivative (P 0)).eval (1 / 2) = v₀ from hp₀_val.2.2.2, hgp0,
          show periodicDeriv uCurr ((1 / 2 : ℝ) : UnitAddCircle) = v₀ from rfl]
    · have h1m : erratumHermiteMesh.nodes (1 : Fin 2).succ ∈ erratumHermiteMesh.cell 1 := by
        rw [PeriodicMesh.cell_def]; exact ⟨(erratumHermiteMesh.strictMono
          ((1 : Fin 2).castSucc_lt_succ)).le, le_rfl⟩
      nth_rw 1 [erratumHermiteMesh.gridPoint_def]
      rw [periodicIteratedDeriv_coe,
        (iteratedDeriv_eq_of_memPiecewisePolySpace hcd_c (fun x hx ↦
          periodicLift_periodicGluePoly_eq_eval erratumHermiteMesh hP_compat 1 hx)).2
          k (by omega) _ h1m, show erratumHermiteMesh.nodes (1 : Fin 2).succ = 1 from
          erratumHermiteMesh.nodes_last]
      interval_cases k
      · simp only [Function.iterate_zero, id_eq, periodicIteratedDeriv_zero]
        rw [show (P 1).eval 1 = 0 from hp₁_val.2.1, hgp1,
          show uCurr ((1 : ℝ) : UnitAddCircle) = u₁ from rfl, hu₁_zero]
      · simp only [Function.iterate_one, ← periodicDeriv_def]
        rw [show (derivative (P 1)).eval 1 = v₁ from hp₁_val.2.2.2, hgp1,
          show periodicDeriv uCurr ((1 : ℝ) : UnitAddCircle) = v₁ from rfl]
  let Ih0 (u : UnitAddCircle → ℝ) : UnitAddCircle → ℝ :=
    @ite _ (u = w) (Classical.propDecidable _) c (erratumHermiteIh u)
  have hIh0 : IsPeriodicHermiteInterp erratumHermiteMesh 2 Ih0 :=
    (isPeriodicHermiteInterp_iff _ _ _).mpr ⟨by norm_num, fun u hu ↦ by
      by_cases h : u = w
      · subst h; simp only [Ih0, ↓reduceIte]; exact ⟨hc_mem.1, hc_nod⟩
      · simp only [Ih0, h, ↓reduceIte]; exact ((isPeriodicHermiteInterp_iff _ _ _).mp
          (isPeriodicHermiteInterp_periodicHermiteInterp erratumHermiteMesh (by norm_num))).2 u hu⟩
  have huCurr_eq : uCurr = c := by
    simpa [Ih0] using (periodicHermiteInterp_unique erratumHermiteMesh hIh0 hw_cd).symm
  have hP'_compat : IsPeriodicCompatiblePoly erratumHermiteMesh 0 3 (fun i ↦ derivative (P i)) :=
    erratumHermiteCellDeriv_compat v₀ v₁
  have hd_eq : periodicLift (periodicDeriv uCurr) =
      periodicLift (periodicGluePoly erratumHermiteMesh (fun i ↦ derivative (P i))) := by
    rw [periodicDeriv_def, periodicLift_periodicIteratedDeriv, huCurr_eq]
    exact hc_mem.2 1 le_rfl
  have hdu_16 : periodicDeriv uCurr ((1 / 6 : ℝ) : UnitAddCircle) = -(1 / 3 : ℝ) * v₀ := by
    rw [← periodicLift_apply (periodicDeriv uCurr), hd_eq,
      periodicLift_periodicGluePoly_eq_eval erratumHermiteMesh hP'_compat 0
        (hcell0 (1 / 6) (by norm_num))]
    exact erratumHermiteCell0Poly_deriv_one_sixth v₀ v₁
  have hdu_56 : periodicDeriv uCurr ((5 / 6 : ℝ) : UnitAddCircle) = -(1 / 3 : ℝ) * v₀ := by
    rw [← periodicLift_apply (periodicDeriv uCurr), hd_eq,
      periodicLift_periodicGluePoly_eq_eval erratumHermiteMesh hP'_compat 1
        (hcell1 (5 / 6) (by norm_num))]
    exact erratumHermiteCell1Poly_deriv_five_sixths v₀ v₁
  refine ⟨2, erratumHermiteMesh, 1, 1 / 72, Real.sin, erratumGridUPrev, 1, zero_lt_one,
    by norm_num, hSin.1, hU_hs, hU_poly, hU_fix, hthresh, ?_⟩
  dsimp only
  have hzM : ((1 : ℝ) : UnitAddCircle) -
      ((Real.sin u₁ * (1 / 72) + Real.sqrt 2 * Real.sqrt (1 * (1 / 72)) : ℝ) : UnitAddCircle) =
      ((5 / 6 : ℝ) : UnitAddCircle) := by
    rw [hu₁_zero, Real.sin_zero, zero_mul, zero_add, hsqrt, ← QuotientAddGroup.mk_sub,
      show (1 : ℝ) - 1 / 6 = 5 / 6 by norm_num]
  have hzP : ((1 : ℝ) : UnitAddCircle) -
      ((Real.sin u₁ * (1 / 72) - Real.sqrt 2 * Real.sqrt (1 * (1 / 72)) : ℝ) : UnitAddCircle) =
      ((1 / 6 : ℝ) : UnitAddCircle) := by
    rw [hu₁_zero, Real.sin_zero, zero_mul, zero_sub, hsqrt, ← QuotientAddGroup.mk_sub,
      show (1 : ℝ) - -(1 / 6 : ℝ) = 1 / 6 + 1 by ring, QuotientAddGroup.mk_add,
      AddCircle.coe_period (1 : ℝ), add_zero]
  rw [hgp1, hu₁_eq, hv₁_eq, hzM, hzP, hdu_56, hdu_16, hu₁_zero,
    (Real.hasDerivAt_sin 0).deriv, Real.cos_zero, hU_56.2, hU_16.2, hv₁_val, hv₀_val]
  have hpi_gt : (0 : ℝ) < Real.pi := Real.pi_pos
  have hpi_lt : Real.pi < 4 := Real.pi_lt_four
  have hd1_pos : (0 : ℝ) < 1 + Real.pi / 108 := by linarith
  have hd0_pos : (0 : ℝ) < 1 - Real.pi / 108 := by linarith
  have hnum_lt : (1 / 2 : ℝ) * (-(1 / 3 : ℝ) * ((-(2 * Real.pi / 3)) / (1 - Real.pi / 108)) +
      -(1 / 3 : ℝ) * ((-(2 * Real.pi / 3)) / (1 - Real.pi / 108))) < 2 * Real.pi / 3 := by
    rw [show (1 / 2 : ℝ) * (-(1 / 3 : ℝ) * ((-(2 * Real.pi / 3)) / (1 - Real.pi / 108)) +
        -(1 / 3 : ℝ) * ((-(2 * Real.pi / 3)) / (1 - Real.pi / 108))) =
        (2 * Real.pi / 9) / (1 - Real.pi / 108) by ring, div_lt_iff₀ hd0_pos]
    nlinarith
  have hden_eq : 1 + 1 / 72 / 2 * 1 * (2 * Real.pi * (4 * (5 / 6) - 3) +
      2 * Real.pi * (1 - 4 * (1 / 6))) = 1 + Real.pi / 108 := by ring
  rw [hden_eq]
  exact ne_of_gt (div_lt_div_of_pos_right hnum_lt hd1_pos)

end Papers.arxiv_2508_03455
