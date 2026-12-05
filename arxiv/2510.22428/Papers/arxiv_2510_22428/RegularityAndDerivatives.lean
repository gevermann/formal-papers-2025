module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vincent E. Coll, Jr. and Lee B. Whitt,
   "Self-Generated Measures and the Centroid Rigidity of Power Laws", arXiv:2510.22428,
   https://arxiv.org/abs/2510.22428. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2510_22428/README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2510_22428.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.Algebra.Order.Field

/-!
# Regularity, Derivative Identities, and Integral Reductions

Regularity and differential identities for primitives and normalized moments, improper and
Lebesgue-integrable integral reductions, Lebesgue non-integrability counterexamples, and the
universal integration-by-parts identity for $D(a)$ (`arXiv:2510.22428`, Section 4, Appendix,
and Supplementary Note).

## Main declarations
- `hasDerivAt_xBar`, `hasDerivAt_yBar`, `hasDerivAt_normMomentA`, `hasDerivAt_normMomentB`,
  `hasDerivAt_normMomentC`, `hasDerivAt_theta`, `hasDerivAt_theta_eq`: exact derivative
  identities on $(0, \infty)$.
- `contDiffOn_normMomentA`, `contDiffOn_normMomentB`, `contDiffOn_normMomentC`,
  `contDiffOn_theta`, `reg_ABC`: $C^1(0, \infty)$ regularity of $A, B, C, \theta$.
- `tendsto_integral_rescaledShape_mul_elasticity`,
  `tendsto_integral_id_mul_rescaledShape_mul_elasticity`,
  `tendsto_integral_rescaledShape_sq_mul_elasticity`, `tendsto_integral_theta_deriv`:
  improper-integral versions of the Appendix derivative reductions.
- `integral_rescaledShape_mul_elasticity`, `integral_id_mul_rescaledShape_mul_elasticity`,
  `integral_rescaledShape_sq_mul_elasticity`, `deriv_theta_eq_integral`: Lebesgue-integrable
  versions of the Appendix derivative reductions.
- `tendsto_weighted_elasticity_mean`, `weighted_elasticity_mean_eq`: universal identity
  $\frac{1}{D(a)} \int_0^1 (s - \theta(a))^2 g_a(s) E(as)\,ds = \frac{(1 - \theta(a))^2}{D(a)} - 3$.
- `oscillatoryCounterexample1`, `oscillatoryCounterexample2`: smooth positive functions with
  $f(0^+) = 0$ for which $u f'(u)$ and $u^2 f'(u)$ fail Lebesgue integrability on $[0, 1]$.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2510_22428

section RegularityAndDerivatives

private lemma contDiffOn_of_hasDerivAt_Ioi {g g' : ℝ → ℝ} {n : ℕ}
    (hderiv : ∀ a > 0, HasDerivAt g (g' a) a)
    (hg' : ContDiffOn ℝ n g' (Ioi 0)) :
    ContDiffOn ℝ (n + 1) g (Ioi 0) := by
  rw [contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
  refine ⟨fun a ha ↦ (hderiv a ha).differentiableAt.differentiableWithinAt,
    fun h ↦ by simp at h, ?_⟩
  exact hg'.congr fun a ha ↦ (hderiv a ha).deriv

private lemma continuousOn_deriv_of_contDiffOn_one {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Ioi 0)) :
    ContinuousOn (deriv f) (Ioi 0) :=
  ((contDiffOn_succ_iff_deriv_of_isOpen (n := 0) isOpen_Ioi).mp hf).2.2.continuousOn

/-- Smoothness of the primitive $F(a) = \int_0^a f(x)\,dx$ on $(0, \infty)$ when $f$ is $C^n$
on $(0, \infty)$ with $f(0^+) = 0$. -/
theorem contDiffOn_fnF {f : ℝ → ℝ} {n : ℕ}
    (hf : ContDiffOn ℝ n f (Ioi 0))
    (h0 : Tendsto f (nhdsWithin 0 (Ioi 0)) (nhds 0)) :
    ContDiffOn ℝ (n + 1) (fnF f) (Ioi 0) :=
  contDiffOn_of_hasDerivAt_Ioi
    (fun _ ha ↦ hasDerivAt_fnF hf.continuousOn h0 ha) hf

/-- Smoothness of the first-moment primitive $H(a) = \int_0^a x f(x)\,dx$ on $(0, \infty)$ when
$f$ is $C^n$ on $(0, \infty)$ with $f(0^+) = 0$. -/
theorem contDiffOn_fnH {f : ℝ → ℝ} {n : ℕ}
    (hf : ContDiffOn ℝ n f (Ioi 0))
    (h0 : Tendsto f (nhdsWithin 0 (Ioi 0)) (nhds 0)) :
    ContDiffOn ℝ (n + 1) (fnH f) (Ioi 0) :=
  contDiffOn_of_hasDerivAt_Ioi
    (fun _ ha ↦ hasDerivAt_fnH hf.continuousOn h0 ha)
    (contDiffOn_id.mul hf)

/-- Smoothness of the second-power primitive $G(a) = \int_0^a f(x)^2\,dx$ on $(0, \infty)$ when
$f$ is $C^n$ on $(0, \infty)$ with $f(0^+) = 0$. -/
theorem contDiffOn_fnG {f : ℝ → ℝ} {n : ℕ}
    (hf : ContDiffOn ℝ n f (Ioi 0))
    (h0 : Tendsto f (nhdsWithin 0 (Ioi 0)) (nhds 0)) :
    ContDiffOn ℝ (n + 1) (fnG f) (Ioi 0) :=
  contDiffOn_of_hasDerivAt_Ioi
    (fun _ ha ↦ hasDerivAt_fnG hf.continuousOn h0 ha) (hf.pow 2)

/-- Derivative of the centroid abscissa $\bar x'(a) = \frac{f(a)}{F(a)} (a - \bar x(a))$ for
$a > 0$. -/
theorem hasDerivAt_xBar {f : ℝ → ℝ}
    (hc : ContinuousOn f (Ioi 0))
    (h0 : Tendsto f (nhdsWithin 0 (Ioi 0)) (nhds 0))
    (hf_pos : ∀ x > 0, 0 < f x) {a : ℝ} (ha : 0 < a) :
    HasDerivAt (xBar f) ((f a / fnF f a) * (a - xBar f a)) a := by
  have hF_pos : 0 < fnF f a := fnF_pos hc h0 hf_pos ha
  have hF : HasDerivAt (fnF f) (f a) a := hasDerivAt_fnF hc h0 ha
  have hH : HasDerivAt (fnH f) (a * f a) a := hasDerivAt_fnH hc h0 ha
  have hdiv := hH.fun_div hF hF_pos.ne'
  have h_eq : ((a * f a) * fnF f a - fnH f a * f a) / fnF f a ^ 2 =
      (f a / fnF f a) * (a - xBar f a) := by
    rw [xBar_def]
    have hF_ne : fnF f a ≠ 0 := hF_pos.ne'
    field_simp
  rw [show xBar f = fun x ↦ fnH f x / fnF f x from funext (xBar_def f)]
  exact hdiv.congr_deriv h_eq

/-- Derivative of the centroid height $\bar y'(a) = \frac{f(a)^2 F(a) - G(a) f(a)}{2 F(a)^2}$
for $a > 0$. -/
theorem hasDerivAt_yBar {f : ℝ → ℝ}
    (hc : ContinuousOn f (Ioi 0))
    (h0 : Tendsto f (nhdsWithin 0 (Ioi 0)) (nhds 0))
    (hf_pos : ∀ x > 0, 0 < f x) {a : ℝ} (ha : 0 < a) :
    HasDerivAt (yBar f) ((f a ^ 2 * fnF f a - fnG f a * f a) / (2 * fnF f a ^ 2)) a := by
  have hF_pos : 0 < fnF f a := fnF_pos hc h0 hf_pos ha
  have hF : HasDerivAt (fun x ↦ 2 * fnF f x) (2 * f a) a := (hasDerivAt_fnF hc h0 ha).const_mul 2
  have hG : HasDerivAt (fnG f) (f a ^ 2) a := hasDerivAt_fnG hc h0 ha
  have hdiv := hG.fun_div hF (mul_pos two_pos hF_pos).ne'
  have h_eq : (f a ^ 2 * (2 * fnF f a) - fnG f a * (2 * f a)) / (2 * fnF f a) ^ 2 =
      (f a ^ 2 * fnF f a - fnG f a * f a) / (2 * fnF f a ^ 2) := by
    have hF_ne : fnF f a ≠ 0 := hF_pos.ne'
    field_simp
  rw [show yBar f = fun x ↦ fnG f x / (2 * fnF f x) from funext (yBar_def f)]
  exact hdiv.congr_deriv h_eq

/-- Derivative identity $A'(a) = \frac{1 - (1 + E(a)) A(a)}{a}$ for $a > 0$. -/
theorem hasDerivAt_normMomentA {f : ℝ → ℝ}
    (hd : DifferentiableOn ℝ f (Ioi 0))
    (h0 : Tendsto f (nhdsWithin 0 (Ioi 0)) (nhds 0))
    (hf_pos : ∀ x > 0, 0 < f x) {a : ℝ} (ha : 0 < a) :
    HasDerivAt (normMomentA f) ((1 - (1 + elasticity f a) * normMomentA f a) / a) a := by
  have hc : ContinuousOn f (Ioi 0) := hd.continuousOn
  have hf : HasDerivAt f (deriv f a) a :=
    (hd.differentiableAt (isOpen_Ioi.mem_nhds ha)).hasDerivAt
  have hF : HasDerivAt (fnF f) (f a) a := hasDerivAt_fnF hc h0 ha
  have hden : HasDerivAt (fun x ↦ x * f x) (1 * f a + a * deriv f a) a :=
    (hasDerivAt_id a).mul hf
  have hfa_ne : f a ≠ 0 := (hf_pos a ha).ne'
  have hdiv := hF.fun_div hden (mul_ne_zero ha.ne' hfa_ne)
  have h_ev : (fun x ↦ fnF f x / (x * f x)) =ᶠ[nhds a] normMomentA f := by
    filter_upwards [eventually_ne_nhds ha.ne'] with x hx
    exact (normMomentA_eq_div hx).symm
  have h_eq : (f a * (a * f a) - fnF f a * (1 * f a + a * deriv f a)) / (a * f a) ^ 2 =
      (1 - (1 + elasticity f a) * normMomentA f a) / a := by
    rw [normMomentA_eq_div ha.ne', elasticity_def]
    have ha_ne : a ≠ 0 := ha.ne'
    field_simp
  exact (hdiv.congr_of_eventuallyEq h_ev.symm).congr_deriv h_eq

/-- Derivative identity $B'(a) = \frac{1 - (2 + E(a)) B(a)}{a}$ for $a > 0$. -/
theorem hasDerivAt_normMomentB {f : ℝ → ℝ}
    (hd : DifferentiableOn ℝ f (Ioi 0))
    (h0 : Tendsto f (nhdsWithin 0 (Ioi 0)) (nhds 0))
    (hf_pos : ∀ x > 0, 0 < f x) {a : ℝ} (ha : 0 < a) :
    HasDerivAt (normMomentB f) ((1 - (2 + elasticity f a) * normMomentB f a) / a) a := by
  have hc : ContinuousOn f (Ioi 0) := hd.continuousOn
  have hf : HasDerivAt f (deriv f a) a :=
    (hd.differentiableAt (isOpen_Ioi.mem_nhds ha)).hasDerivAt
  have hH : HasDerivAt (fnH f) (a * f a) a := hasDerivAt_fnH hc h0 ha
  have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * a ^ 1) a := hasDerivAt_pow 2 a
  have hden : HasDerivAt (fun x ↦ x ^ 2 * f x) (2 * a ^ 1 * f a + a ^ 2 * deriv f a) a :=
    hsq.mul hf
  have hfa_ne : f a ≠ 0 := (hf_pos a ha).ne'
  have hdiv := hH.fun_div hden (mul_ne_zero (pow_ne_zero 2 ha.ne') hfa_ne)
  have h_ev : (fun x ↦ fnH f x / (x ^ 2 * f x)) =ᶠ[nhds a] normMomentB f := by
    filter_upwards [eventually_ne_nhds ha.ne'] with x hx
    exact (normMomentB_eq_div hx).symm
  have h_eq : ((a * f a) * (a ^ 2 * f a) - fnH f a * (2 * a ^ 1 * f a + a ^ 2 * deriv f a)) /
      (a ^ 2 * f a) ^ 2 = (1 - (2 + elasticity f a) * normMomentB f a) / a := by
    rw [normMomentB_eq_div ha.ne', elasticity_def]
    have ha_ne : a ≠ 0 := ha.ne'
    field_simp
  exact (hdiv.congr_of_eventuallyEq h_ev.symm).congr_deriv h_eq

/-- Derivative identity $C'(a) = \frac{1 - (1 + 2 E(a)) C(a)}{a}$ for $a > 0$. -/
theorem hasDerivAt_normMomentC {f : ℝ → ℝ}
    (hd : DifferentiableOn ℝ f (Ioi 0))
    (h0 : Tendsto f (nhdsWithin 0 (Ioi 0)) (nhds 0))
    (hf_pos : ∀ x > 0, 0 < f x) {a : ℝ} (ha : 0 < a) :
    HasDerivAt (normMomentC f) ((1 - (1 + 2 * elasticity f a) * normMomentC f a) / a) a := by
  have hc : ContinuousOn f (Ioi 0) := hd.continuousOn
  have hf : HasDerivAt f (deriv f a) a :=
    (hd.differentiableAt (isOpen_Ioi.mem_nhds ha)).hasDerivAt
  have hG : HasDerivAt (fnG f) (f a ^ 2) a := hasDerivAt_fnG hc h0 ha
  have hfsq : HasDerivAt (fun x ↦ f x ^ 2) (2 * f a ^ 1 * deriv f a) a := hf.pow 2
  have hden : HasDerivAt (fun x ↦ x * f x ^ 2)
      (1 * f a ^ 2 + a * (2 * f a ^ 1 * deriv f a)) a :=
    (hasDerivAt_id a).mul hfsq
  have hfa_ne : f a ≠ 0 := (hf_pos a ha).ne'
  have hdiv := hG.fun_div hden (mul_ne_zero ha.ne' (pow_ne_zero 2 hfa_ne))
  have h_ev : (fun x ↦ fnG f x / (x * f x ^ 2)) =ᶠ[nhds a] normMomentC f := by
    filter_upwards [eventually_ne_nhds ha.ne'] with x hx
    exact (normMomentC_eq_div hx).symm
  have h_eq : (f a ^ 2 * (a * f a ^ 2) -
      fnG f a * (1 * f a ^ 2 + a * (2 * f a ^ 1 * deriv f a))) / (a * f a ^ 2) ^ 2 =
      (1 - (1 + 2 * elasticity f a) * normMomentC f a) / a := by
    rw [normMomentC_eq_div ha.ne', elasticity_def]
    have ha_ne : a ≠ 0 := ha.ne'
    field_simp
  exact (hdiv.congr_of_eventuallyEq h_ev.symm).congr_deriv h_eq

/-- Quotient-rule derivative $\theta'(a) = \frac{B'(a) A(a) - B(a) A'(a)}{A(a)^2}$ for $a > 0$. -/
theorem hasDerivAt_theta {f : ℝ → ℝ}
    (hd : DifferentiableOn ℝ f (Ioi 0))
    (h0 : Tendsto f (nhdsWithin 0 (Ioi 0)) (nhds 0))
    (hf_pos : ∀ x > 0, 0 < f x) {a : ℝ} (ha : 0 < a) :
    HasDerivAt (theta f)
      ((deriv (normMomentB f) a * normMomentA f a -
        normMomentB f a * deriv (normMomentA f) a) / normMomentA f a ^ 2) a := by
  have hc : ContinuousOn f (Ioi 0) := hd.continuousOn
  have hA : HasDerivAt (normMomentA f) (deriv (normMomentA f) a) a :=
    (hasDerivAt_normMomentA hd h0 hf_pos ha).differentiableAt.hasDerivAt
  have hB : HasDerivAt (normMomentB f) (deriv (normMomentB f) a) a :=
    (hasDerivAt_normMomentB hd h0 hf_pos ha).differentiableAt.hasDerivAt
  rw [show theta f = fun x ↦ normMomentB f x / normMomentA f x from funext (theta_def f)]
  exact hB.fun_div hA (normMomentA_pos hc h0 hf_pos ha).ne'

/-- Closed-form derivative $\theta'(a) = \frac{A(a) - A(a) B(a) - B(a)}{a A(a)^2}$ for
$a > 0$. -/
theorem hasDerivAt_theta_eq {f : ℝ → ℝ}
    (hd : DifferentiableOn ℝ f (Ioi 0))
    (h0 : Tendsto f (nhdsWithin 0 (Ioi 0)) (nhds 0))
    (hf_pos : ∀ x > 0, 0 < f x) {a : ℝ} (ha : 0 < a) :
    HasDerivAt (theta f)
      ((normMomentA f a - normMomentA f a * normMomentB f a - normMomentB f a) /
        (a * normMomentA f a ^ 2)) a := by
  have hc : ContinuousOn f (Ioi 0) := hd.continuousOn
  have hA := hasDerivAt_normMomentA hd h0 hf_pos ha
  have hB := hasDerivAt_normMomentB hd h0 hf_pos ha
  have hth := hasDerivAt_theta hd h0 hf_pos ha
  rw [hA.deriv, hB.deriv] at hth
  have h_eq : (((1 - (2 + elasticity f a) * normMomentB f a) / a) * normMomentA f a -
      normMomentB f a * ((1 - (1 + elasticity f a) * normMomentA f a) / a)) /
      normMomentA f a ^ 2 =
      (normMomentA f a - normMomentA f a * normMomentB f a - normMomentB f a) /
        (a * normMomentA f a ^ 2) := by
    have ha_ne : a ≠ 0 := ha.ne'
    have hA_ne : normMomentA f a ≠ 0 := (normMomentA_pos hc h0 hf_pos ha).ne'
    field_simp
    ring
  exact hth.congr_deriv h_eq

private lemma continuousOn_elasticity {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Ioi 0))
    (hf_pos : ∀ x > 0, 0 < f x) :
    ContinuousOn (elasticity f) (Ioi 0) := by
  have h_deriv_cont : ContinuousOn (deriv f) (Ioi 0) :=
    continuousOn_deriv_of_contDiffOn_one hf
  rw [show elasticity f = fun x ↦ x * deriv f x / f x from funext (elasticity_def f)]
  exact (continuousOn_id.mul h_deriv_cont).div hf.continuousOn (fun x hx ↦ (hf_pos x hx).ne')

/-- $C^1(0, \infty)$ regularity of $A(a)$ when $f \in C^1(0, \infty)$ with $f > 0$ and
$f(0^+) = 0$. -/
theorem contDiffOn_normMomentA {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Ioi 0))
    (h0 : Tendsto f (nhdsWithin 0 (Ioi 0)) (nhds 0))
    (hf_pos : ∀ x > 0, 0 < f x) :
    ContDiffOn ℝ 1 (normMomentA f) (Ioi 0) := by
  have hc : ContinuousOn f (Ioi 0) := hf.continuousOn
  have hd : DifferentiableOn ℝ f (Ioi 0) := hf.differentiableOn one_ne_zero
  have hA_cont : ContinuousOn (normMomentA f) (Ioi 0) := by
    refine ContinuousOn.congr ?_ (fun a ha ↦ normMomentA_eq_div (ne_of_gt ha))
    exact (contDiffOn_fnF hf h0).continuousOn.div (continuousOn_id.mul hc)
      (fun a ha ↦ mul_ne_zero (ne_of_gt ha) (hf_pos a ha).ne')
  have hE_cont : ContinuousOn (elasticity f) (Ioi 0) := continuousOn_elasticity hf hf_pos
  refine contDiffOn_of_hasDerivAt_Ioi (n := 0)
    (fun a ha ↦ hasDerivAt_normMomentA hd h0 hf_pos ha) ?_
  rw [Nat.cast_zero, contDiffOn_zero]
  exact ((continuousOn_const.sub ((continuousOn_const.add hE_cont).mul hA_cont)).div
    continuousOn_id (fun a ha ↦ ne_of_gt ha))

/-- $C^1(0, \infty)$ regularity of $B(a)$ when $f \in C^1(0, \infty)$ with $f > 0$ and
$f(0^+) = 0$. -/
theorem contDiffOn_normMomentB {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Ioi 0))
    (h0 : Tendsto f (nhdsWithin 0 (Ioi 0)) (nhds 0))
    (hf_pos : ∀ x > 0, 0 < f x) :
    ContDiffOn ℝ 1 (normMomentB f) (Ioi 0) := by
  have hc : ContinuousOn f (Ioi 0) := hf.continuousOn
  have hd : DifferentiableOn ℝ f (Ioi 0) := hf.differentiableOn one_ne_zero
  have hB_cont : ContinuousOn (normMomentB f) (Ioi 0) := by
    refine ContinuousOn.congr ?_ (fun a ha ↦ normMomentB_eq_div (ne_of_gt ha))
    exact (contDiffOn_fnH hf h0).continuousOn.div ((continuousOn_id.pow 2).mul hc)
      (fun a ha ↦ mul_ne_zero (pow_ne_zero 2 (ne_of_gt ha)) (hf_pos a ha).ne')
  have hE_cont : ContinuousOn (elasticity f) (Ioi 0) := continuousOn_elasticity hf hf_pos
  refine contDiffOn_of_hasDerivAt_Ioi (n := 0)
    (fun a ha ↦ hasDerivAt_normMomentB hd h0 hf_pos ha) ?_
  rw [Nat.cast_zero, contDiffOn_zero]
  exact ((continuousOn_const.sub ((continuousOn_const.add hE_cont).mul hB_cont)).div
    continuousOn_id (fun a ha ↦ ne_of_gt ha))

/-- $C^1(0, \infty)$ regularity of $C(a)$ when $f \in C^1(0, \infty)$ with $f > 0$ and
$f(0^+) = 0$. -/
theorem contDiffOn_normMomentC {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Ioi 0))
    (h0 : Tendsto f (nhdsWithin 0 (Ioi 0)) (nhds 0))
    (hf_pos : ∀ x > 0, 0 < f x) :
    ContDiffOn ℝ 1 (normMomentC f) (Ioi 0) := by
  have hc : ContinuousOn f (Ioi 0) := hf.continuousOn
  have hd : DifferentiableOn ℝ f (Ioi 0) := hf.differentiableOn one_ne_zero
  have hC_cont : ContinuousOn (normMomentC f) (Ioi 0) := by
    refine ContinuousOn.congr ?_ (fun a ha ↦ normMomentC_eq_div (ne_of_gt ha))
    exact (contDiffOn_fnG hf h0).continuousOn.div (continuousOn_id.mul (hc.pow 2))
      (fun a ha ↦ mul_ne_zero (ne_of_gt ha) (pow_ne_zero 2 (hf_pos a ha).ne'))
  have hE_cont : ContinuousOn (elasticity f) (Ioi 0) := continuousOn_elasticity hf hf_pos
  refine contDiffOn_of_hasDerivAt_Ioi (n := 0)
    (fun a ha ↦ hasDerivAt_normMomentC hd h0 hf_pos ha) ?_
  rw [Nat.cast_zero, contDiffOn_zero]
  exact ((continuousOn_const.sub ((continuousOn_const.add (continuousOn_const.mul hE_cont)).mul
    hC_cont)).div continuousOn_id (fun a ha ↦ ne_of_gt ha))

/-- $C^1(0, \infty)$ regularity of $\theta(a)$ when $f \in C^1(0, \infty)$ with $f > 0$ and
$f(0^+) = 0$. -/
theorem contDiffOn_theta {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Ioi 0))
    (h0 : Tendsto f (nhdsWithin 0 (Ioi 0)) (nhds 0))
    (hf_pos : ∀ x > 0, 0 < f x) :
    ContDiffOn ℝ 1 (theta f) (Ioi 0) := by
  have hc : ContinuousOn f (Ioi 0) := hf.continuousOn
  exact (contDiffOn_normMomentB hf h0 hf_pos).div (contDiffOn_normMomentA hf h0 hf_pos)
    (fun a ha ↦ (normMomentA_pos hc h0 hf_pos ha).ne')

/-- Supplement regularity and derivative formulas for $A, B, C, \theta$ under $C^2(0, \infty)$
regularity. -/
theorem reg_ABC {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Ioi 0))
    (h0 : Tendsto f (nhdsWithin 0 (Ioi 0)) (nhds 0))
    (hf_pos : ∀ x > 0, 0 < f x) :
    ContDiffOn ℝ 1 (normMomentA f) (Ioi 0) ∧
    ContDiffOn ℝ 1 (normMomentB f) (Ioi 0) ∧
    ContDiffOn ℝ 1 (normMomentC f) (Ioi 0) ∧
    ContDiffOn ℝ 1 (theta f) (Ioi 0) ∧
    ∀ a > 0,
      HasDerivAt (normMomentA f) ((1 - (1 + elasticity f a) * normMomentA f a) / a) a ∧
      HasDerivAt (normMomentB f) ((1 - (2 + elasticity f a) * normMomentB f a) / a) a ∧
      HasDerivAt (normMomentC f) ((1 - (1 + 2 * elasticity f a) * normMomentC f a) / a) a ∧
      HasDerivAt (theta f)
        ((deriv (normMomentB f) a * normMomentA f a -
          normMomentB f a * deriv (normMomentA f) a) / normMomentA f a ^ 2) a := by
  have hf1 : ContDiffOn ℝ 1 f (Ioi 0) := hf.of_le (by norm_num)
  have hd : DifferentiableOn ℝ f (Ioi 0) := hf1.differentiableOn one_ne_zero
  refine ⟨contDiffOn_normMomentA hf1 h0 hf_pos, contDiffOn_normMomentB hf1 h0 hf_pos,
    contDiffOn_normMomentC hf1 h0 hf_pos, contDiffOn_theta hf1 h0 hf_pos, fun a ha ↦ ?_⟩
  exact ⟨hasDerivAt_normMomentA hd h0 hf_pos ha, hasDerivAt_normMomentB hd h0 hf_pos ha,
    hasDerivAt_normMomentC hd h0 hf_pos ha, hasDerivAt_theta hd h0 hf_pos ha⟩

end RegularityAndDerivatives

section IntegralReductions

private lemma integral_sub_eq_of_hasDerivAt_Ioo {g g' : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hc : ContinuousOn g (Icc a b))
    (hderiv : ∀ x ∈ Ioo a b, HasDerivAt g (g' x) x)
    (hg' : ContinuousOn g' (Icc a b)) :
    ∫ x in a..b, g' x = g b - g a := by
  have ha_mem : Icc a b ∈ nhdsWithin a (Ioi a) :=
    mem_nhdsWithin.mpr ⟨Iio b, isOpen_Iio, hab, fun x hx ↦ ⟨hx.2.le, hx.1.le⟩⟩
  have hb_mem : Icc a b ∈ nhdsWithin b (Iio b) :=
    mem_nhdsWithin.mpr ⟨Ioi a, isOpen_Ioi, hab, fun x hx ↦ ⟨hx.1.le, hx.2.le⟩⟩
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hab hderiv
    (hg'.mono (uIcc_of_le hab.le ▸ Subset.rfl)).intervalIntegrable
    ((hc a (left_mem_Icc.mpr hab.le)).mono_left (nhdsWithin_le_of_mem ha_mem))
    ((hc b (right_mem_Icc.mpr hab.le)).mono_left (nhdsWithin_le_of_mem hb_mem))

private lemma pos_of_mem_uIoo_one {δ s : ℝ} (hδ : 0 ≤ δ) (hs : s ∈ uIoo δ 1) : 0 < s := by
  rcases le_total δ 1 with h | h
  · rw [uIoo_of_le h] at hs
    exact lt_of_le_of_lt hδ hs.1
  · rw [uIoo_of_ge h] at hs
    exact zero_lt_one.trans hs.1

private lemma integral_sub_comp_mul_left (H G : ℝ → ℝ) {a δ c : ℝ} (ha : a ≠ 0)
    (h_congr : ∀ s ∈ uIoo δ 1, H s = c * G (a * s)) :
    ∫ s in δ..1, H s = (c / a) * ∫ u in (a * δ)..a, G u := by
  rw [intervalIntegral.integral_congr_uIoo h_congr, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left G ha, mul_one, smul_eq_mul, div_eq_mul_inv]
  ring

/-- Substitution $\int_\delta^1 g_a(s) E(as)\,ds = \frac{1}{a f(a)} \int_{a\delta}^a u f'(u)\,du$
for $a > 0$ and $\delta > 0$. -/
theorem integral_rescaledShape_mul_elasticity_eq_div {f : ℝ → ℝ}
    (hf_pos : ∀ x > 0, 0 < f x) {a δ : ℝ} (ha : 0 < a) (hδ : 0 < δ) :
    (∫ s in δ..1, rescaledShape f a s * elasticity f (a * s)) =
      (1 / (a * f a)) * ∫ u in (a * δ)..a, u * deriv f u := by
  have h_sub := integral_sub_comp_mul_left
    (fun s ↦ rescaledShape f a s * elasticity f (a * s)) (fun u ↦ u * deriv f u)
    (c := (f a)⁻¹) ha.ne' fun s hs ↦ by
      have hfas_ne : f (a * s) ≠ 0 :=
        (hf_pos (a * s) (mul_pos ha (pos_of_mem_uIoo_one hδ.le hs))).ne'
      rw [rescaledShape_def, elasticity_def]
      field_simp
  rw [h_sub, one_div, mul_inv, mul_comm (a⁻¹) ((f a)⁻¹), div_eq_mul_inv]

/-- Substitution
$\int_\delta^1 s g_a(s) E(as)\,ds = \frac{1}{a^2 f(a)} \int_{a\delta}^a u^2 f'(u)\,du$
for $a > 0$ and $\delta > 0$. -/
theorem integral_id_mul_rescaledShape_mul_elasticity_eq_div {f : ℝ → ℝ}
    (hf_pos : ∀ x > 0, 0 < f x) {a δ : ℝ} (ha : 0 < a) (hδ : 0 < δ) :
    (∫ s in δ..1, s * rescaledShape f a s * elasticity f (a * s)) =
      (1 / (a ^ 2 * f a)) * ∫ u in (a * δ)..a, u ^ 2 * deriv f u := by
  have h_sub := integral_sub_comp_mul_left
    (fun s ↦ s * rescaledShape f a s * elasticity f (a * s)) (fun u ↦ u ^ 2 * deriv f u)
    (c := (a * f a)⁻¹) ha.ne' fun s hs ↦ by
      have hfas_ne : f (s * a) ≠ 0 :=
        mul_comm a s ▸ (hf_pos (a * s) (mul_pos ha (pos_of_mem_uIoo_one hδ.le hs))).ne'
      rw [rescaledShape_def, elasticity_def]
      have ha_ne : a ≠ 0 := ha.ne'
      field_simp
  rw [h_sub]
  have ha_ne : a ≠ 0 := ha.ne'
  have hfa_ne : f a ≠ 0 := (hf_pos a ha).ne'
  congr 1
  field_simp

/-- Substitution
$\int_\delta^1 g_a(s)^2 E(as)\,ds = \frac{1}{a f(a)^2} \int_{a\delta}^a u f(u) f'(u)\,du$
for $a > 0$ and $\delta > 0$. -/
theorem integral_rescaledShape_sq_mul_elasticity_eq_div {f : ℝ → ℝ}
    (hf_pos : ∀ x > 0, 0 < f x) {a δ : ℝ} (ha : 0 < a) (hδ : 0 < δ) :
    (∫ s in δ..1, rescaledShape f a s ^ 2 * elasticity f (a * s)) =
      (1 / (a * f a ^ 2)) * ∫ u in (a * δ)..a, u * f u * deriv f u := by
  have h_sub := integral_sub_comp_mul_left
    (fun s ↦ rescaledShape f a s ^ 2 * elasticity f (a * s)) (fun u ↦ u * f u * deriv f u)
    (c := (f a ^ 2)⁻¹) ha.ne' fun s hs ↦ by
      have hfas_ne : f (a * s) ≠ 0 :=
        (hf_pos (a * s) (mul_pos ha (pos_of_mem_uIoo_one hδ.le hs))).ne'
      rw [rescaledShape_def, elasticity_def]
      field_simp
  rw [h_sub]
  have ha_ne : a ≠ 0 := ha.ne'
  have hfa_ne : f a ≠ 0 := (hf_pos a ha).ne'
  congr 1
  field_simp

private lemma integral_Icc_id_mul_deriv {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Ioi 0))
    (h0 : Tendsto f (nhdsWithin 0 (Ioi 0)) (nhds 0))
    {ε a : ℝ} (hε : 0 < ε) (hεa : ε < a) :
    ∫ u in ε..a, u * deriv f u = (a * f a - fnF f a) - (ε * f ε - fnF f ε) := by
  have hc : ContinuousOn f (Ioi 0) := hf.continuousOn
  have hd : DifferentiableOn ℝ f (Ioi 0) := hf.differentiableOn one_ne_zero
  have hdc : ContinuousOn (deriv f) (Ioi 0) := continuousOn_deriv_of_contDiffOn_one hf
  have hsub : Icc ε a ⊆ Ioi 0 := fun x hx ↦ hε.trans_le hx.1
  have hg : ContinuousOn (fun u ↦ u * f u - fnF f u) (Icc ε a) :=
    (continuousOn_id.mul (hc.mono hsub)).sub
      ((continuousOn_fnF hc h0).mono (hsub.trans Ioi_subset_Ici_self))
  have hg' : ContinuousOn (fun u ↦ u * deriv f u) (Icc ε a) :=
    continuousOn_id.mul (hdc.mono hsub)
  refine integral_sub_eq_of_hasDerivAt_Ioo hεa hg (fun u hu ↦ ?_) hg'
  have hu_pos : 0 < u := hε.trans hu.1
  have hfu : HasDerivAt f (deriv f u) u :=
    (hd.differentiableAt (isOpen_Ioi.mem_nhds hu_pos)).hasDerivAt
  exact (((hasDerivAt_id u).mul hfu).sub (hasDerivAt_fnF hc h0 hu_pos)).congr_deriv
    (by dsimp; ring)

private lemma integral_Icc_sq_mul_deriv {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Ioi 0))
    (h0 : Tendsto f (nhdsWithin 0 (Ioi 0)) (nhds 0))
    {ε a : ℝ} (hε : 0 < ε) (hεa : ε < a) :
    ∫ u in ε..a, u ^ 2 * deriv f u =
      (a ^ 2 * f a - 2 * fnH f a) - (ε ^ 2 * f ε - 2 * fnH f ε) := by
  have hc : ContinuousOn f (Ioi 0) := hf.continuousOn
  have hd : DifferentiableOn ℝ f (Ioi 0) := hf.differentiableOn one_ne_zero
  have hdc : ContinuousOn (deriv f) (Ioi 0) := continuousOn_deriv_of_contDiffOn_one hf
  have hsub : Icc ε a ⊆ Ioi 0 := fun x hx ↦ hε.trans_le hx.1
  have hg : ContinuousOn (fun u ↦ u ^ 2 * f u - 2 * fnH f u) (Icc ε a) :=
    ((continuousOn_id.pow 2).mul (hc.mono hsub)).sub
      (continuousOn_const.mul ((continuousOn_fnH hc h0).mono (hsub.trans Ioi_subset_Ici_self)))
  have hg' : ContinuousOn (fun u ↦ u ^ 2 * deriv f u) (Icc ε a) :=
    (continuousOn_id.pow 2).mul (hdc.mono hsub)
  refine integral_sub_eq_of_hasDerivAt_Ioo hεa hg (fun u hu ↦ ?_) hg'
  have hu_pos : 0 < u := hε.trans hu.1
  have hfu : HasDerivAt f (deriv f u) u :=
    (hd.differentiableAt (isOpen_Ioi.mem_nhds hu_pos)).hasDerivAt
  exact (((hasDerivAt_pow 2 u).mul hfu).sub
    ((hasDerivAt_fnH hc h0 hu_pos).const_mul 2)).congr_deriv (by dsimp; ring)

private lemma integral_Icc_id_mul_self_mul_deriv {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Ioi 0))
    (h0 : Tendsto f (nhdsWithin 0 (Ioi 0)) (nhds 0))
    {ε a : ℝ} (hε : 0 < ε) (hεa : ε < a) :
    ∫ u in ε..a, u * f u * deriv f u =
      (1 / 2 : ℝ) * ((a * f a ^ 2 - fnG f a) - (ε * f ε ^ 2 - fnG f ε)) := by
  have hc : ContinuousOn f (Ioi 0) := hf.continuousOn
  have hd : DifferentiableOn ℝ f (Ioi 0) := hf.differentiableOn one_ne_zero
  have hdc : ContinuousOn (deriv f) (Ioi 0) := continuousOn_deriv_of_contDiffOn_one hf
  have hsub : Icc ε a ⊆ Ioi 0 := fun x hx ↦ hε.trans_le hx.1
  have hg : ContinuousOn (fun u ↦ (1 / 2 : ℝ) * (u * f u ^ 2 - fnG f u)) (Icc ε a) :=
    continuousOn_const.mul
      ((continuousOn_id.mul ((hc.mono hsub).pow 2)).sub
        ((continuousOn_fnG hc h0).mono (hsub.trans Ioi_subset_Ici_self)))
  have hg' : ContinuousOn (fun u ↦ u * f u * deriv f u) (Icc ε a) :=
    (continuousOn_id.mul (hc.mono hsub)).mul (hdc.mono hsub)
  have h_eq : (1 / 2 : ℝ) * ((a * f a ^ 2 - fnG f a) - (ε * f ε ^ 2 - fnG f ε)) =
      (1 / 2 : ℝ) * (a * f a ^ 2 - fnG f a) - (1 / 2 : ℝ) * (ε * f ε ^ 2 - fnG f ε) := by ring
  rw [h_eq]
  refine integral_sub_eq_of_hasDerivAt_Ioo hεa hg (fun u hu ↦ ?_) hg'
  have hu_pos : 0 < u := hε.trans hu.1
  have hfu : HasDerivAt f (deriv f u) u :=
    (hd.differentiableAt (isOpen_Ioi.mem_nhds hu_pos)).hasDerivAt
  exact ((((hasDerivAt_id u).mul (hfu.pow 2)).sub (hasDerivAt_fnG hc h0 hu_pos)).const_mul
    (1 / 2 : ℝ)).congr_deriv (by dsimp; ring)

private lemma tendsto_mul_right_zero_right {g : ℝ → ℝ}
    (hg : Tendsto g (nhdsWithin 0 (Ioi 0)) (nhds 0)) :
    Tendsto (fun x : ℝ ↦ x * g x) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  simpa using (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).mul hg

private lemma tendsto_const_mul_nhdsWithin_zero {a : ℝ} (ha : 0 < a) :
    Tendsto (fun δ ↦ a * δ) (nhdsWithin 0 (Ioi 0)) (nhdsWithin 0 (Ioi 0)) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_, eventually_nhdsWithin_of_forall fun δ (hδ : 0 < δ) ↦ mul_pos ha hδ⟩
  have h1 : Tendsto (fun δ : ℝ ↦ a * δ) (nhds 0) (nhds (a * 0)) :=
    tendsto_const_nhds.mul tendsto_id
  rw [mul_zero] at h1
  exact h1.mono_left nhdsWithin_le_nhds

private lemma tendsto_integral_of_antideriv {H B : ℝ → ℝ} {a : ℝ} (c : ℝ) (ha : 0 < a)
    (hsub : ∀ δ, 0 < δ → δ < 1 → ∫ s in δ..1, H s = c * (B a - B (a * δ)))
    (hB0 : Tendsto B (nhdsWithin 0 (Ioi 0)) (nhds 0)) :
    Tendsto (fun δ ↦ ∫ s in δ..1, H s) (nhdsWithin 0 (Ioi 0)) (nhds (c * B a)) := by
  have h_ev : (fun δ ↦ c * (B a - B (a * δ))) =ᶠ[nhdsWithin 0 (Ioi 0)]
      fun δ ↦ ∫ s in δ..1, H s := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (eventually_lt_nhds zero_lt_one)]
      with δ hδ hδ1
    exact (hsub δ hδ hδ1).symm
  have h_lim : Tendsto (fun δ ↦ c * (B a - B (a * δ))) (nhdsWithin 0 (Ioi 0))
      (nhds (c * (B a - 0))) :=
    tendsto_const_nhds.mul
      (tendsto_const_nhds.sub (hB0.comp (tendsto_const_mul_nhdsWithin_zero ha)))
  simpa only [sub_zero] using h_lim.congr' h_ev

private lemma tendsto_fnF_zero {f : ℝ → ℝ}
    (hc : ContinuousOn f (Ioi 0)) (h0 : Tendsto f (nhdsWithin 0 (Ioi 0)) (nhds 0)) :
    Tendsto (fnF f) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  simpa using ((continuousOn_fnF hc h0) 0 self_mem_Ici).mono_left
    (nhdsWithin_mono 0 Ioi_subset_Ici_self)

private lemma tendsto_fnH_zero {f : ℝ → ℝ}
    (hc : ContinuousOn f (Ioi 0)) (h0 : Tendsto f (nhdsWithin 0 (Ioi 0)) (nhds 0)) :
    Tendsto (fnH f) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  simpa using ((continuousOn_fnH hc h0) 0 self_mem_Ici).mono_left
    (nhdsWithin_mono 0 Ioi_subset_Ici_self)

private lemma tendsto_fnG_zero {f : ℝ → ℝ}
    (hc : ContinuousOn f (Ioi 0)) (h0 : Tendsto f (nhdsWithin 0 (Ioi 0)) (nhds 0)) :
    Tendsto (fnG f) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  simpa using ((continuousOn_fnG hc h0) 0 self_mem_Ici).mono_left
    (nhdsWithin_mono 0 Ioi_subset_Ici_self)

/-- Improper-integral version of the first derivative reduction:
$\lim_{\delta \to 0^+} \int_\delta^1 g_a(s) E(as)\,ds = 1 - A(a)$ for all $a > 0$. -/
theorem tendsto_integral_rescaledShape_mul_elasticity {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Ioi 0))
    (h0 : Tendsto f (nhdsWithin 0 (Ioi 0)) (nhds 0))
    (hf_pos : ∀ x > 0, 0 < f x) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun δ ↦ ∫ s in δ..1, rescaledShape f a s * elasticity f (a * s))
      (nhdsWithin 0 (Ioi 0)) (nhds (1 - normMomentA f a)) := by
  have hc : ContinuousOn f (Ioi 0) := hf.continuousOn
  have hB0 : Tendsto (fun u ↦ u * f u - fnF f u) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    simpa using (tendsto_mul_right_zero_right h0).sub (tendsto_fnF_zero hc h0)
  have h_lim := tendsto_integral_of_antideriv (1 / (a * f a)) ha (fun δ hδ hδ1 ↦ by
    rw [integral_rescaledShape_mul_elasticity_eq_div hf_pos ha hδ,
      integral_Icc_id_mul_deriv hf h0 (mul_pos ha hδ) (mul_lt_of_lt_one_right ha hδ1)]) hB0
  have h_val : (1 / (a * f a)) * (a * f a - fnF f a) = 1 - normMomentA f a := by
    rw [normMomentA_eq_div ha.ne']
    have ha_ne : a ≠ 0 := ha.ne'
    have hfa_ne : f a ≠ 0 := (hf_pos a ha).ne'
    field_simp
  exact h_val ▸ h_lim

/-- Improper-integral version of the second derivative reduction:
$\lim_{\delta \to 0^+} \int_\delta^1 s g_a(s) E(as)\,ds = 1 - 2 B(a)$ for all $a > 0$. -/
theorem tendsto_integral_id_mul_rescaledShape_mul_elasticity {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Ioi 0))
    (h0 : Tendsto f (nhdsWithin 0 (Ioi 0)) (nhds 0))
    (hf_pos : ∀ x > 0, 0 < f x) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun δ ↦ ∫ s in δ..1, s * rescaledShape f a s * elasticity f (a * s))
      (nhdsWithin 0 (Ioi 0)) (nhds (1 - 2 * normMomentB f a)) := by
  have hc : ContinuousOn f (Ioi 0) := hf.continuousOn
  have hB0 : Tendsto (fun u ↦ u ^ 2 * f u - 2 * fnH f u) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    have hsq : Tendsto (fun u : ℝ ↦ u ^ 2 * f u) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
      simpa using ((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).pow 2).mul h0
    have hH2 : Tendsto (fun u ↦ 2 * fnH f u) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
      simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul (tendsto_fnH_zero hc h0)
    simpa using hsq.sub hH2
  have h_lim := tendsto_integral_of_antideriv (1 / (a ^ 2 * f a)) ha (fun δ hδ hδ1 ↦ by
    rw [integral_id_mul_rescaledShape_mul_elasticity_eq_div hf_pos ha hδ,
      integral_Icc_sq_mul_deriv hf h0 (mul_pos ha hδ) (mul_lt_of_lt_one_right ha hδ1)]) hB0
  have h_val : (1 / (a ^ 2 * f a)) * (a ^ 2 * f a - 2 * fnH f a) = 1 - 2 * normMomentB f a := by
    rw [normMomentB_eq_div ha.ne']
    have ha_ne : a ≠ 0 := ha.ne'
    have hfa_ne : f a ≠ 0 := (hf_pos a ha).ne'
    field_simp
  exact h_val ▸ h_lim

/-- Improper-integral version of the third derivative reduction:
$\lim_{\delta \to 0^+} \int_\delta^1 g_a(s)^2 E(as)\,ds = \frac{1 - C(a)}{2}$ for all $a > 0$. -/
theorem tendsto_integral_rescaledShape_sq_mul_elasticity {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Ioi 0))
    (h0 : Tendsto f (nhdsWithin 0 (Ioi 0)) (nhds 0))
    (hf_pos : ∀ x > 0, 0 < f x) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun δ ↦ ∫ s in δ..1, rescaledShape f a s ^ 2 * elasticity f (a * s))
      (nhdsWithin 0 (Ioi 0)) (nhds ((1 - normMomentC f a) / 2)) := by
  have hc : ContinuousOn f (Ioi 0) := hf.continuousOn
  have hB0 : Tendsto (fun u ↦ (1 / 2 : ℝ) * (u * f u ^ 2 - fnG f u))
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    have hid : Tendsto (fun u : ℝ ↦ u * f u ^ 2) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
      simpa using (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).mul (h0.pow 2)
    simpa using (tendsto_const_nhds (x := (1 / 2 : ℝ))).mul (hid.sub (tendsto_fnG_zero hc h0))
  have h_lim := tendsto_integral_of_antideriv (1 / (a * f a ^ 2)) ha (fun δ hδ hδ1 ↦ by
    rw [integral_rescaledShape_sq_mul_elasticity_eq_div hf_pos ha hδ,
      integral_Icc_id_mul_self_mul_deriv hf h0 (mul_pos ha hδ)
        (mul_lt_of_lt_one_right ha hδ1)]
    ring) hB0
  have h_val : (1 / (a * f a ^ 2)) * ((1 / 2 : ℝ) * (a * f a ^ 2 - fnG f a)) =
      (1 - normMomentC f a) / 2 := by
    rw [normMomentC_eq_div ha.ne']
    have ha_ne : a ≠ 0 := ha.ne'
    have hfa_ne : f a ≠ 0 := (hf_pos a ha).ne'
    field_simp
  exact h_val ▸ h_lim

/-- Improper-integral formula for $\theta'(a)$:
$\lim_{\delta \to 0^+} \frac{1}{a A(a)} \int_\delta^1 (s - \theta(a)) g_a(s) E(as)\,ds =
\theta'(a)$. -/
theorem tendsto_integral_theta_deriv {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Ioi 0))
    (h0 : Tendsto f (nhdsWithin 0 (Ioi 0)) (nhds 0))
    (hf_pos : ∀ x > 0, 0 < f x) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun δ ↦ (1 / (a * normMomentA f a)) *
        ∫ s in δ..1, (s - theta f a) * rescaledShape f a s * elasticity f (a * s))
      (nhdsWithin 0 (Ioi 0)) (nhds (deriv (theta f) a)) := by
  have hc : ContinuousOn f (Ioi 0) := hf.continuousOn
  have hd : DifferentiableOn ℝ f (Ioi 0) := hf.differentiableOn one_ne_zero
  have hE_cont : ContinuousOn (fun s ↦ elasticity f (a * s)) (Ioi 0) :=
    (continuousOn_elasticity hf hf_pos).comp (continuousOn_const.mul continuousOn_id)
      (fun s hs ↦ mul_pos ha hs)
  have hg_cont : ContinuousOn (rescaledShape f a) (Ioi 0) :=
    (hc.comp (continuousOn_const.mul continuousOn_id) (fun s hs ↦ mul_pos ha hs)).div_const (f a)
  have h_ev : (fun δ ↦ (1 / (a * normMomentA f a)) *
      ((∫ s in δ..1, s * rescaledShape f a s * elasticity f (a * s)) -
        theta f a * ∫ s in δ..1, rescaledShape f a s * elasticity f (a * s)))
      =ᶠ[nhdsWithin 0 (Ioi 0)]
      fun δ ↦ (1 / (a * normMomentA f a)) *
        ∫ s in δ..1, (s - theta f a) * rescaledShape f a s * elasticity f (a * s) := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (eventually_lt_nhds zero_lt_one)]
      with δ hδ hδ1
    have hsub : uIcc δ 1 ⊆ Ioi 0 := by
      rw [uIcc_of_le hδ1.le]
      exact fun s hs ↦ hδ.trans_le hs.1
    have hi1 : IntervalIntegrable (fun s ↦ s * rescaledShape f a s * elasticity f (a * s))
        volume δ 1 :=
      ((continuousOn_id.mul hg_cont).mul hE_cont |>.mono hsub).intervalIntegrable
    have hi2 : IntervalIntegrable (fun s ↦ rescaledShape f a s * elasticity f (a * s))
        volume δ 1 :=
      ((hg_cont.mul hE_cont).mono hsub).intervalIntegrable
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub hi1 (hi2.const_mul _)]
    congr 1
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    ring
  refine Tendsto.congr' h_ev ?_
  have h1 := tendsto_integral_id_mul_rescaledShape_mul_elasticity hf h0 hf_pos ha
  have h2 := tendsto_integral_rescaledShape_mul_elasticity hf h0 hf_pos ha
  have h_lim := (tendsto_const_nhds (x := (1 / (a * normMomentA f a) : ℝ))).mul
    (h1.sub ((tendsto_const_nhds (x := theta f a)).mul h2))
  have h_eq : (1 / (a * normMomentA f a)) *
      ((1 - 2 * normMomentB f a) - theta f a * (1 - normMomentA f a)) =
      deriv (theta f) a := by
    rw [(hasDerivAt_theta_eq hd h0 hf_pos ha).deriv, theta_def]
    have ha_ne : a ≠ 0 := ha.ne'
    have hA_ne : normMomentA f a ≠ 0 := (normMomentA_pos hc h0 hf_pos ha).ne'
    field_simp
    ring
  exact h_eq ▸ h_lim

private lemma integral_reduction_pair (B : ℝ → ℝ) {H G : ℝ → ℝ} {a c val : ℝ} (ha : 0 < a)
    (hsub : ∫ s in (0 : ℝ)..1, H s = c * ∫ u in (0 : ℝ)..a, G u)
    (hB_deriv : ∀ u ∈ Ioo 0 a, HasDerivAt B (G u) u)
    (hB0 : Tendsto B (nhdsWithin 0 (Ioi 0)) (nhds 0))
    (hBa : Tendsto B (nhdsWithin a (Iio a)) (nhds (B a)))
    (hi : IntervalIntegrable G volume 0 a)
    (h_val : c * B a = val) :
    (∫ s in (0 : ℝ)..1, H s) = c * ∫ u in (0 : ℝ)..a, G u ∧
    (∫ s in (0 : ℝ)..1, H s) = val := by
  have h_ibp : ∫ u in (0 : ℝ)..a, G u = B a :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto ha hB_deriv hi hB0 hBa).trans
      (sub_zero _)
  exact ⟨hsub, by rw [hsub, h_ibp, h_val]⟩

/-- Lebesgue-integrable version of the first derivative reduction: when $u \mapsto u f'(u)$ is
interval integrable on $[0, a]$,
$\int_0^1 g_a(s) E(as)\,ds = \frac{1}{a f(a)} \int_0^a u f'(u)\,du = 1 - A(a)$. -/
theorem integral_rescaledShape_mul_elasticity {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Ioi 0))
    (h0 : Tendsto f (nhdsWithin 0 (Ioi 0)) (nhds 0))
    (hf_pos : ∀ x > 0, 0 < f x) {a : ℝ} (ha : 0 < a)
    (hi : IntervalIntegrable (fun u ↦ u * deriv f u) volume 0 a) :
    (∫ s in (0 : ℝ)..1, rescaledShape f a s * elasticity f (a * s)) =
      (1 / (a * f a)) * ∫ u in (0 : ℝ)..a, u * deriv f u ∧
    (∫ s in (0 : ℝ)..1, rescaledShape f a s * elasticity f (a * s)) = 1 - normMomentA f a := by
  have hc : ContinuousOn f (Ioi 0) := hf.continuousOn
  have hd : DifferentiableOn ℝ f (Ioi 0) := hf.differentiableOn one_ne_zero
  have h_sub_eq : (∫ s in (0 : ℝ)..1, rescaledShape f a s * elasticity f (a * s)) =
      (1 / (a * f a)) * ∫ u in (0 : ℝ)..a, u * deriv f u := by
    have h1 := integral_sub_comp_mul_left
      (fun s ↦ rescaledShape f a s * elasticity f (a * s)) (fun u ↦ u * deriv f u)
      (δ := 0) (c := (f a)⁻¹) ha.ne' fun s hs ↦ by
        have hfas_ne : f (a * s) ≠ 0 :=
          (hf_pos (a * s) (mul_pos ha (pos_of_mem_uIoo_one le_rfl hs))).ne'
        rw [rescaledShape_def, elasticity_def]
        field_simp
    simpa [one_div, mul_inv, mul_comm (a⁻¹) ((f a)⁻¹), div_eq_mul_inv] using h1
  refine integral_reduction_pair (fun u ↦ u * f u - fnF f u) ha h_sub_eq
    (fun u hu ↦ ?_) ?_ ?_ hi ?_
  · have hfu : HasDerivAt f (deriv f u) u :=
      (hd.differentiableAt (isOpen_Ioi.mem_nhds hu.1)).hasDerivAt
    exact (((hasDerivAt_id u).mul hfu).sub (hasDerivAt_fnF hc h0 hu.1)).congr_deriv
      (by dsimp; ring)
  · simpa using (tendsto_mul_right_zero_right h0).sub (tendsto_fnF_zero hc h0)
  · exact ((continuousAt_id.mul (hc.continuousAt (isOpen_Ioi.mem_nhds ha))).sub
      ((continuousOn_fnF hc h0).continuousAt (Ici_mem_nhds ha))).continuousWithinAt
  · rw [normMomentA_eq_div ha.ne']
    have ha_ne : a ≠ 0 := ha.ne'
    have hfa_ne : f a ≠ 0 := (hf_pos a ha).ne'
    field_simp

/-- Lebesgue-integrable version of the second derivative reduction: when $u \mapsto u^2 f'(u)$ is
interval integrable on $[0, a]$,
$\int_0^1 s g_a(s) E(as)\,ds = \frac{1}{a^2 f(a)} \int_0^a u^2 f'(u)\,du = 1 - 2 B(a)$. -/
theorem integral_id_mul_rescaledShape_mul_elasticity {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Ioi 0))
    (h0 : Tendsto f (nhdsWithin 0 (Ioi 0)) (nhds 0))
    (hf_pos : ∀ x > 0, 0 < f x) {a : ℝ} (ha : 0 < a)
    (hi : IntervalIntegrable (fun u ↦ u ^ 2 * deriv f u) volume 0 a) :
    (∫ s in (0 : ℝ)..1, s * rescaledShape f a s * elasticity f (a * s)) =
      (1 / (a ^ 2 * f a)) * ∫ u in (0 : ℝ)..a, u ^ 2 * deriv f u ∧
    (∫ s in (0 : ℝ)..1, s * rescaledShape f a s * elasticity f (a * s)) =
      1 - 2 * normMomentB f a := by
  have hc : ContinuousOn f (Ioi 0) := hf.continuousOn
  have hd : DifferentiableOn ℝ f (Ioi 0) := hf.differentiableOn one_ne_zero
  have h_sub_eq : (∫ s in (0 : ℝ)..1, s * rescaledShape f a s * elasticity f (a * s)) =
      (1 / (a ^ 2 * f a)) * ∫ u in (0 : ℝ)..a, u ^ 2 * deriv f u := by
    have h1 := integral_sub_comp_mul_left
      (fun s ↦ s * rescaledShape f a s * elasticity f (a * s)) (fun u ↦ u ^ 2 * deriv f u)
      (δ := 0) (c := (a * f a)⁻¹) ha.ne' fun s hs ↦ by
        have hfas_ne : f (s * a) ≠ 0 :=
          mul_comm a s ▸ (hf_pos (a * s) (mul_pos ha (pos_of_mem_uIoo_one le_rfl hs))).ne'
        rw [rescaledShape_def, elasticity_def]
        have ha_ne : a ≠ 0 := ha.ne'
        field_simp
    rw [mul_zero] at h1
    rw [h1]
    have ha_ne : a ≠ 0 := ha.ne'
    have hfa_ne : f a ≠ 0 := (hf_pos a ha).ne'
    congr 1
    field_simp
  refine integral_reduction_pair (fun u ↦ u ^ 2 * f u - 2 * fnH f u) ha h_sub_eq
    (fun u hu ↦ ?_) ?_ ?_ hi ?_
  · have hfu : HasDerivAt f (deriv f u) u :=
      (hd.differentiableAt (isOpen_Ioi.mem_nhds hu.1)).hasDerivAt
    exact (((hasDerivAt_pow 2 u).mul hfu).sub
      ((hasDerivAt_fnH hc h0 hu.1).const_mul 2)).congr_deriv (by ring)
  · have hsq : Tendsto (fun u : ℝ ↦ u ^ 2 * f u) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
      simpa using ((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).pow 2).mul h0
    have hH2 : Tendsto (fun u ↦ 2 * fnH f u) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
      simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul (tendsto_fnH_zero hc h0)
    simpa using hsq.sub hH2
  · exact (((continuousAt_id.pow 2).mul (hc.continuousAt (isOpen_Ioi.mem_nhds ha))).sub
      (continuousAt_const.mul
        ((continuousOn_fnH hc h0).continuousAt (Ici_mem_nhds ha)))).continuousWithinAt
  · rw [normMomentB_eq_div ha.ne']
    have ha_ne : a ≠ 0 := ha.ne'
    have hfa_ne : f a ≠ 0 := (hf_pos a ha).ne'
    field_simp

/-- Lebesgue-integrable version of the third derivative reduction: when
$u \mapsto u f(u) f'(u)$ is interval integrable on $[0, a]$,
$\int_0^1 g_a(s)^2 E(as)\,ds = \frac{1}{a f(a)^2} \int_0^a u f(u) f'(u)\,du =
\frac{1 - C(a)}{2}$. -/
theorem integral_rescaledShape_sq_mul_elasticity {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Ioi 0))
    (h0 : Tendsto f (nhdsWithin 0 (Ioi 0)) (nhds 0))
    (hf_pos : ∀ x > 0, 0 < f x) {a : ℝ} (ha : 0 < a)
    (hi : IntervalIntegrable (fun u ↦ u * f u * deriv f u) volume 0 a) :
    (∫ s in (0 : ℝ)..1, rescaledShape f a s ^ 2 * elasticity f (a * s)) =
      (1 / (a * f a ^ 2)) * ∫ u in (0 : ℝ)..a, u * f u * deriv f u ∧
    (∫ s in (0 : ℝ)..1, rescaledShape f a s ^ 2 * elasticity f (a * s)) =
      (1 - normMomentC f a) / 2 := by
  have hc : ContinuousOn f (Ioi 0) := hf.continuousOn
  have hd : DifferentiableOn ℝ f (Ioi 0) := hf.differentiableOn one_ne_zero
  have h_sub_eq : (∫ s in (0 : ℝ)..1, rescaledShape f a s ^ 2 * elasticity f (a * s)) =
      (1 / (a * f a ^ 2)) * ∫ u in (0 : ℝ)..a, u * f u * deriv f u := by
    have h1 := integral_sub_comp_mul_left
      (fun s ↦ rescaledShape f a s ^ 2 * elasticity f (a * s)) (fun u ↦ u * f u * deriv f u)
      (δ := 0) (c := (f a ^ 2)⁻¹) ha.ne' fun s hs ↦ by
        have hfas_ne : f (a * s) ≠ 0 :=
          (hf_pos (a * s) (mul_pos ha (pos_of_mem_uIoo_one le_rfl hs))).ne'
        rw [rescaledShape_def, elasticity_def]
        field_simp
    rw [mul_zero] at h1
    rw [h1]
    have ha_ne : a ≠ 0 := ha.ne'
    have hfa_ne : f a ≠ 0 := (hf_pos a ha).ne'
    congr 1
    field_simp
  refine integral_reduction_pair (fun u ↦ (1 / 2 : ℝ) * (u * f u ^ 2 - fnG f u)) ha h_sub_eq
    (fun u hu ↦ ?_) ?_ ?_ hi ?_
  · have hfu : HasDerivAt f (deriv f u) u :=
      (hd.differentiableAt (isOpen_Ioi.mem_nhds hu.1)).hasDerivAt
    exact ((((hasDerivAt_id u).mul (hfu.pow 2)).sub (hasDerivAt_fnG hc h0 hu.1)).const_mul
      (1 / 2 : ℝ)).congr_deriv (by dsimp; ring)
  · have hid : Tendsto (fun u : ℝ ↦ u * f u ^ 2) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
      simpa using (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).mul (h0.pow 2)
    simpa using (tendsto_const_nhds (x := (1 / 2 : ℝ))).mul (hid.sub (tendsto_fnG_zero hc h0))
  · exact (continuousAt_const.mul
      ((continuousAt_id.mul ((hc.continuousAt (isOpen_Ioi.mem_nhds ha)).pow 2)).sub
        ((continuousOn_fnG hc h0).continuousAt (Ici_mem_nhds ha)))).continuousWithinAt
  · rw [normMomentC_eq_div ha.ne']
    have ha_ne : a ≠ 0 := ha.ne'
    have hfa_ne : f a ≠ 0 := (hf_pos a ha).ne'
    field_simp

/-- Lebesgue-integrable formula for $\theta'(a)$:
$\theta'(a) = \frac{1}{a A(a)} \int_0^1 (s - \theta(a)) g_a(s) E(as)\,ds$. -/
theorem deriv_theta_eq_integral {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Ioi 0))
    (h0 : Tendsto f (nhdsWithin 0 (Ioi 0)) (nhds 0))
    (hf_pos : ∀ x > 0, 0 < f x) {a : ℝ} (ha : 0 < a)
    (hi1 : IntervalIntegrable (fun u ↦ u * deriv f u) volume 0 a)
    (hi2 : IntervalIntegrable (fun u ↦ u ^ 2 * deriv f u) volume 0 a) :
    deriv (theta f) a = (1 / (a * normMomentA f a)) *
      ∫ s in (0 : ℝ)..1, (s - theta f a) * rescaledShape f a s * elasticity f (a * s) := by
  have hc : ContinuousOn f (Ioi 0) := hf.continuousOn
  have hd : DifferentiableOn ℝ f (Ioi 0) := hf.differentiableOn one_ne_zero
  have hI1 := (integral_rescaledShape_mul_elasticity hf h0 hf_pos ha hi1).2
  have hI2 := (integral_id_mul_rescaledShape_mul_elasticity hf h0 hf_pos ha hi2).2
  have hints1 : IntervalIntegrable (fun s ↦ s * rescaledShape f a s * elasticity f (a * s))
      volume 0 1 := by
    have h_comp : IntervalIntegrable (fun s ↦ (a * s) ^ 2 * deriv f (a * s)) volume 0 1 := by
      simpa [ha.ne'] using hi2.comp_mul_left (c := a)
    refine (h_comp.const_mul (a * f a)⁻¹).congr_uIoo fun s hs ↦ ?_
    rw [uIoo_of_le zero_le_one] at hs
    have hfas_ne : f (a * s) ≠ 0 := (hf_pos (a * s) (mul_pos ha hs.1)).ne'
    rw [rescaledShape_def, elasticity_def]
    have ha_ne : a ≠ 0 := ha.ne'
    field_simp
  have hints2 : IntervalIntegrable (fun s ↦ rescaledShape f a s * elasticity f (a * s))
      volume 0 1 := by
    have h_comp : IntervalIntegrable (fun s ↦ (a * s) * deriv f (a * s)) volume 0 1 := by
      simpa [ha.ne'] using hi1.comp_mul_left (c := a)
    refine (h_comp.const_mul (f a)⁻¹).congr_uIoo fun s hs ↦ ?_
    rw [uIoo_of_le zero_le_one] at hs
    have hfas_ne : f (a * s) ≠ 0 := (hf_pos (a * s) (mul_pos ha hs.1)).ne'
    rw [rescaledShape_def, elasticity_def]
    field_simp
  have h_split : (∫ s in (0 : ℝ)..1, (s - theta f a) * rescaledShape f a s * elasticity f (a * s)) =
      (∫ s in (0 : ℝ)..1, s * rescaledShape f a s * elasticity f (a * s)) -
        theta f a * ∫ s in (0 : ℝ)..1, rescaledShape f a s * elasticity f (a * s) := by
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub hints1 (hints2.const_mul _)]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    ring
  rw [h_split, hI1, hI2, (hasDerivAt_theta_eq hd h0 hf_pos ha).deriv, theta_def]
  have ha_ne : a ≠ 0 := ha.ne'
  have hA_ne : normMomentA f a ≠ 0 := (normMomentA_pos hc h0 hf_pos ha).ne'
  field_simp
  ring

private lemma intervalIntegrable_sq_mul_of_continuousOn_Ioi {f : ℝ → ℝ}
    (hc : ContinuousOn f (Ioi 0))
    (h0 : Tendsto f (nhdsWithin 0 (Ioi 0)) (nhds 0))
    {a : ℝ} (ha : 0 ≤ a) :
    IntervalIntegrable (fun x ↦ x ^ 2 * f x) volume 0 a :=
  ((intervalIntegrable_id_mul_of_continuousOn_Ioi hc h0 ha).continuousOn_mul
    continuousOn_id).congr_ae (ae_of_all _ fun x ↦ by dsimp; ring)

private noncomputable def weightedMeanAntideriv (f : ℝ → ℝ) (a : ℝ) (u : ℝ) : ℝ :=
  let th := theta f a
  u * (u - a * th) ^ 2 * f u - 3 * (∫ t in (0 : ℝ)..u, t ^ 2 * f t) +
    4 * (a * th) * fnH f u - (a * th) ^ 2 * fnF f u

private lemma weightedMeanAntideriv_props {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Ioi 0))
    (h0 : Tendsto f (nhdsWithin 0 (Ioi 0)) (nhds 0))
    (hf_pos : ∀ x > 0, 0 < f x) {a : ℝ} (ha : 0 < a) :
    ContinuousOn (weightedMeanAntideriv f a) (Ici 0) ∧
    weightedMeanAntideriv f a 0 = 0 ∧
    (∀ u > 0, HasDerivAt (weightedMeanAntideriv f a)
      (u * (u - a * theta f a) ^ 2 * deriv f u) u) ∧
    weightedMeanAntideriv f a a =
      a ^ 3 * f a * ((1 - theta f a) ^ 2 - 3 * quadNormalizerD f a) := by
  have hc : ContinuousOn f (Ioi 0) := hf.continuousOn
  have hd : DifferentiableOn ℝ f (Ioi 0) := hf.differentiableOn one_ne_zero
  set th := theta f a
  set M2 := ∫ u in (0 : ℝ)..a, u ^ 2 * f u
  have hi_M2 : IntervalIntegrable (fun u ↦ u ^ 2 * f u) volume 0 a :=
    intervalIntegrable_sq_mul_of_continuousOn_Ioi hc h0 ha.le
  have hM2_deriv : ∀ u > 0,
      HasDerivAt (fun x ↦ ∫ t in (0 : ℝ)..x, t ^ 2 * f t) (u ^ 2 * f u) u := by
    intro u hu
    have hi_u1 : IntervalIntegrable (fun t ↦ t ^ 2 * f t) volume 0 (u + 1) :=
      intervalIntegrable_sq_mul_of_continuousOn_Ioi hc h0 (by linarith)
    refine intervalIntegral.integral_hasDerivAt_right
      (hi_u1.mono_set (uIcc_subset_uIcc_left (mem_uIcc.mpr (Or.inl ⟨hu.le, by linarith⟩))))
      (((continuousOn_id.pow 2).mul hc).stronglyMeasurableAtFilter isOpen_Ioi u hu)
      ((continuousAt_id.pow 2).mul (hc.continuousAt (isOpen_Ioi.mem_nhds hu)))
  have hM2_cont : ContinuousOn (fun x ↦ ∫ t in (0 : ℝ)..x, t ^ 2 * f t) (Ici 0) := by
    intro x hx
    rcases eq_or_lt_of_le hx with rfl | hx_pos
    · have hi_x1 : ContinuousOn (fun y ↦ ∫ t in (0 : ℝ)..y, t ^ 2 * f t) (Icc 0 1) := by
        simpa using intervalIntegral.continuousOn_primitive_interval'
          (intervalIntegrable_sq_mul_of_continuousOn_Ioi hc h0 zero_le_one) (by simp)
      have hmem : Icc (0 : ℝ) 1 ∈ nhdsWithin (0 : ℝ) (Ici 0) :=
        mem_nhdsWithin.mpr ⟨Iio 1, isOpen_Iio, zero_lt_one, fun y hy ↦ ⟨hy.2, hy.1.le⟩⟩
      exact (hi_x1 0 (left_mem_Icc.mpr zero_le_one)).mono_left (nhdsWithin_le_of_mem hmem)
    · exact (hM2_deriv x hx_pos).continuousAt.continuousWithinAt
  have hD_rel : a ^ 3 * f a * quadNormalizerD f a =
      M2 - 2 * (a * th) * fnH f a + (a * th) ^ 2 * fnF f a := by
    have h_sub : (∫ s in (0 : ℝ)..1, (s - th) ^ 2 * rescaledShape f a s) =
        (a ^ 3 * f a)⁻¹ * ∫ u in (0 : ℝ)..a, (u - a * th) ^ 2 * f u := by
      have h_congr : (∫ s in (0 : ℝ)..1, (s - th) ^ 2 * rescaledShape f a s) =
          ∫ s in (0 : ℝ)..1, (a ^ 2 * f a)⁻¹ * ((a * s - a * th) ^ 2 * f (a * s)) := by
        refine intervalIntegral.integral_congr fun s _ ↦ ?_
        rw [rescaledShape_def]
        have ha_ne : a ≠ 0 := ha.ne'
        have hfa_ne : f a ≠ 0 := (hf_pos a ha).ne'
        field_simp
      rw [h_congr, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_mul_left (fun u ↦ (u - a * th) ^ 2 * f u) ha.ne']
      simp only [mul_zero, mul_one, smul_eq_mul]
      ring
    have hiF := intervalIntegrable_of_continuousOn_Ioi hc h0 ha.le
    have hiH := intervalIntegrable_id_mul_of_continuousOn_Ioi hc h0 ha.le
    have h_exp : (∫ u in (0 : ℝ)..a, (u - a * th) ^ 2 * f u) =
        M2 - 2 * (a * th) * fnH f a + (a * th) ^ 2 * fnF f a := by
      have h_fun : (fun u ↦ (u - a * th) ^ 2 * f u) =
          fun u ↦ u ^ 2 * f u - 2 * (a * th) * (u * f u) + (a * th) ^ 2 * f u := by
        ext u; ring
      rw [h_fun, intervalIntegral.integral_add
        (hi_M2.sub (hiH.const_mul _)) (hiF.const_mul _),
        intervalIntegral.integral_sub hi_M2 (hiH.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      rfl
    rw [quadNormalizerD_def, h_sub, h_exp]
    have ha_ne : a ≠ 0 := ha.ne'
    have hfa_ne : f a ≠ 0 := (hf_pos a ha).ne'
    field_simp
  have hQ_deriv : ∀ u > 0, HasDerivAt (weightedMeanAntideriv f a)
      (u * (u - a * th) ^ 2 * deriv f u) u := by
    intro u hu
    have hfu : HasDerivAt f (deriv f u) u :=
      (hd.differentiableAt (isOpen_Ioi.mem_nhds hu)).hasDerivAt
    have hsub : HasDerivAt (fun x : ℝ ↦ x - a * th) 1 u := by
      simpa using (hasDerivAt_id u).sub_const (a * th)
    have hp : HasDerivAt (fun x : ℝ ↦ x * (x - a * th) ^ 2)
        (1 * (u - a * th) ^ 2 + u * (2 * (u - a * th) ^ 1 * 1)) u :=
      (hasDerivAt_id u).mul (hsub.pow 2)
    have h1 := ((hp.mul hfu).sub ((hM2_deriv u hu).const_mul 3)).add
      ((hasDerivAt_fnH hc h0 hu).const_mul (4 * (a * th)))
    exact (h1.sub ((hasDerivAt_fnF hc h0 hu).const_mul ((a * th) ^ 2))).congr_deriv (by ring)
  have hQ_cont : ContinuousOn (weightedMeanAntideriv f a) (Ici 0) := by
    have h_id_f : ContinuousOn (fun u ↦ u * f u) (Ici 0) := by
      intro x hx
      rcases eq_or_lt_of_le hx with rfl | hx_pos
      · rw [ContinuousWithinAt, zero_mul]
        have h_ins : Ici (0 : ℝ) = insert 0 (Ioi 0) := by
          ext y; simp [le_iff_eq_or_lt, eq_comm]
        rw [h_ins, nhdsWithin_insert, tendsto_sup]
        exact ⟨by simpa using tendsto_pure_nhds (fun u ↦ u * f u) 0,
          tendsto_mul_right_zero_right h0⟩
      · exact (continuousAt_id.mul
          (hc.continuousAt (isOpen_Ioi.mem_nhds hx_pos))).continuousWithinAt
    have h_term1 : ContinuousOn (fun u ↦ u * (u - a * th) ^ 2 * f u) (Ici 0) := by
      refine (((continuousOn_id.sub (continuousOn_const (c := a * th))).pow 2).mul
        h_id_f).congr (fun u _ ↦ by dsimp; ring)
    exact (((h_term1.sub (continuousOn_const.mul hM2_cont)).add
      (continuousOn_const.mul (continuousOn_fnH hc h0))).sub
      (continuousOn_const.mul (continuousOn_fnF hc h0)))
  have hQ0 : weightedMeanAntideriv f a 0 = 0 := by simp [weightedMeanAntideriv]
  have hF_pos : 0 < fnF f a := fnF_pos hc h0 hf_pos ha
  have hath_F : (a * th) * fnF f a = fnH f a := by
    rw [show th = theta f a from rfl, mul_theta_eq_xBar ha.ne' (hf_pos a ha).ne', xBar_def,
      div_mul_cancel₀ _ hF_pos.ne']
  have hQa : weightedMeanAntideriv f a a =
      a ^ 3 * f a * ((1 - th) ^ 2 - 3 * quadNormalizerD f a) := by
    have hM2_eq : (∫ t in (0 : ℝ)..a, t ^ 2 * f t) = M2 := rfl
    dsimp only [weightedMeanAntideriv]
    rw [hM2_eq]
    have h1 : M2 = a ^ 3 * f a * quadNormalizerD f a +
        2 * (a * th) * fnH f a - (a * th) ^ 2 * fnF f a := by linarith [hD_rel]
    rw [h1]
    calc
      a * (a - a * th) ^ 2 * f a -
          3 * (a ^ 3 * f a * quadNormalizerD f a + 2 * (a * th) * fnH f a -
            (a * th) ^ 2 * fnF f a) +
          4 * (a * th) * fnH f a - (a * th) ^ 2 * fnF f a
        = a ^ 3 * f a * ((1 - th) ^ 2 - 3 * quadNormalizerD f a) -
            2 * (a * th) * (fnH f a - (a * th) * fnF f a) := by ring
      _ = a ^ 3 * f a * ((1 - th) ^ 2 - 3 * quadNormalizerD f a) := by
            rw [hath_F, sub_self, mul_zero, sub_zero]
  exact ⟨hQ_cont, hQ0, hQ_deriv, hQa⟩

private lemma integral_weighted_elasticity_sub_eq {f : ℝ → ℝ}
    (hf_pos : ∀ x > 0, 0 < f x) {a δ : ℝ} (ha : 0 < a) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    (∫ s in δ..1, (s - theta f a) ^ 2 * rescaledShape f a s * elasticity f (a * s)) =
      (a ^ 3 * f a)⁻¹ *
        ∫ u in (a * δ)..a, u * (u - a * theta f a) ^ 2 * deriv f u := by
  have h_congr : (∫ s in δ..1,
      (s - theta f a) ^ 2 * rescaledShape f a s * elasticity f (a * s)) =
      ∫ s in δ..1,
        (a ^ 2 * f a)⁻¹ * ((a * s) * (a * s - a * theta f a) ^ 2 * deriv f (a * s)) := by
    refine intervalIntegral.integral_congr_uIoo fun s hs ↦ ?_
    rw [uIoo_of_le hδ1] at hs
    have hfas_ne : f (a * s) ≠ 0 := (hf_pos (a * s) (mul_pos ha (lt_of_le_of_lt hδ0 hs.1))).ne'
    have hfas_ne' : f (s * a) ≠ 0 := mul_comm a s ▸ hfas_ne
    rw [rescaledShape_def, elasticity_def]
    have ha_ne : a ≠ 0 := ha.ne'
    have hfa_ne : f a ≠ 0 := (hf_pos a ha).ne'
    field_simp
  rw [h_congr, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left
      (fun u ↦ u * (u - a * theta f a) ^ 2 * deriv f u) ha.ne']
  simp only [mul_one, smul_eq_mul]
  ring

/-- Universal improper-integral weighted-elasticity identity (without assuming GSP):
$\lim_{\delta \to 0^+} \frac{1}{D(a)} \int_\delta^1 (s - \theta(a))^2 g_a(s) E(as)\,ds =
\frac{(1 - \theta(a))^2}{D(a)} - 3$. -/
theorem tendsto_weighted_elasticity_mean {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Ioi 0))
    (h0 : Tendsto f (nhdsWithin 0 (Ioi 0)) (nhds 0))
    (hf_pos : ∀ x > 0, 0 < f x) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun δ ↦ (∫ s in δ..1,
        (s - theta f a) ^ 2 * rescaledShape f a s * elasticity f (a * s)) / quadNormalizerD f a)
      (nhdsWithin 0 (Ioi 0))
      (nhds ((1 - theta f a) ^ 2 / quadNormalizerD f a - 3)) := by
  have hc : ContinuousOn f (Ioi 0) := hf.continuousOn
  have hdc : ContinuousOn (deriv f) (Ioi 0) := continuousOn_deriv_of_contDiffOn_one hf
  obtain ⟨hQ_cont, hQ0, hQ_deriv, hQa⟩ := weightedMeanAntideriv_props hf h0 hf_pos ha
  have h_sub_int : ∀ δ, 0 < δ → δ < 1 →
      (∫ s in δ..1, (s - theta f a) ^ 2 * rescaledShape f a s * elasticity f (a * s)) =
        (a ^ 3 * f a)⁻¹ *
          (weightedMeanAntideriv f a a - weightedMeanAntideriv f a (a * δ)) := by
    intro δ hδ hδ1
    rw [integral_weighted_elasticity_sub_eq hf_pos ha hδ.le hδ1.le]
    have haδ : 0 < a * δ := mul_pos ha hδ
    have haδa : a * δ < a := mul_lt_of_lt_one_right ha hδ1
    have hQ'_cont : ContinuousOn (fun u ↦ u * (u - a * theta f a) ^ 2 * deriv f u)
        (Icc (a * δ) a) :=
      ((continuousOn_id.mul ((continuousOn_id.sub continuousOn_const).pow 2)).mul
        (hdc.mono fun u hu ↦ haδ.trans_le hu.1))
    rw [integral_sub_eq_of_hasDerivAt_Ioo haδa (hQ_cont.mono (fun u hu ↦ (haδ.trans_le hu.1).le))
      (fun u hu ↦ hQ_deriv u (haδ.trans hu.1)) hQ'_cont]
  have h_ev : (fun δ ↦ ((a ^ 3 * f a)⁻¹ *
      (weightedMeanAntideriv f a a - weightedMeanAntideriv f a (a * δ))) / quadNormalizerD f a)
      =ᶠ[nhdsWithin 0 (Ioi 0)]
      fun δ ↦ (∫ s in δ..1,
        (s - theta f a) ^ 2 * rescaledShape f a s * elasticity f (a * s)) /
          quadNormalizerD f a := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (eventually_lt_nhds zero_lt_one)]
      with δ hδ hδ1
    rw [h_sub_int δ hδ hδ1]
  refine Tendsto.congr' h_ev ?_
  have h_mul : Tendsto (fun δ ↦ a * δ) (nhdsWithin 0 (Ioi 0)) (nhdsWithin 0 (Ici 0)) :=
    (tendsto_const_mul_nhdsWithin_zero ha).mono_right (nhdsWithin_mono 0 Ioi_subset_Ici_self)
  have hQ_lim : Tendsto (fun δ ↦ weightedMeanAntideriv f a (a * δ))
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    have hQ0' : ContinuousWithinAt (weightedMeanAntideriv f a) (Ici 0) 0 :=
      hQ_cont 0 self_mem_Ici
    rw [ContinuousWithinAt, hQ0] at hQ0'
    exact hQ0'.comp h_mul
  have h_lim := ((tendsto_const_nhds (x := (a ^ 3 * f a)⁻¹)).mul
    ((tendsto_const_nhds (x := weightedMeanAntideriv f a a)).sub hQ_lim)).div_const
    (quadNormalizerD f a)
  have h_val : ((a ^ 3 * f a)⁻¹ * (weightedMeanAntideriv f a a - 0)) / quadNormalizerD f a =
      (1 - theta f a) ^ 2 / quadNormalizerD f a - 3 := by
    simp only [sub_zero]
    rw [hQa]
    have ha_ne : a ≠ 0 := ha.ne'
    have hfa_ne : f a ≠ 0 := (hf_pos a ha).ne'
    have hD_ne : quadNormalizerD f a ≠ 0 := (quadNormalizerD_pos hc h0 hf_pos ha).ne'
    field_simp
  exact h_val ▸ h_lim

/-- Lebesgue-integrable universal weighted-elasticity identity (without assuming GSP):
$\frac{1}{D(a)} \int_0^1 (s - \theta(a))^2 g_a(s) E(as)\,ds =
\frac{(1 - \theta(a))^2}{D(a)} - 3$. -/
theorem weighted_elasticity_mean_eq {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Ioi 0))
    (h0 : Tendsto f (nhdsWithin 0 (Ioi 0)) (nhds 0))
    (hf_pos : ∀ x > 0, 0 < f x) {a : ℝ} (ha : 0 < a)
    (hi : IntervalIntegrable (fun u ↦ u * (u - a * theta f a) ^ 2 * deriv f u) volume 0 a) :
    (∫ s in (0 : ℝ)..1,
        (s - theta f a) ^ 2 * rescaledShape f a s * elasticity f (a * s)) / quadNormalizerD f a =
      (1 - theta f a) ^ 2 / quadNormalizerD f a - 3 := by
  have hc : ContinuousOn f (Ioi 0) := hf.continuousOn
  obtain ⟨hQ_cont, hQ0, hQ_deriv, hQa⟩ := weightedMeanAntideriv_props hf h0 hf_pos ha
  have h_sub_eq : (∫ s in (0 : ℝ)..1,
      (s - theta f a) ^ 2 * rescaledShape f a s * elasticity f (a * s)) =
      (a ^ 3 * f a)⁻¹ * ∫ u in (0 : ℝ)..a, u * (u - a * theta f a) ^ 2 * deriv f u := by
    simpa using integral_weighted_elasticity_sub_eq hf_pos ha le_rfl zero_le_one
  have h_ibp : ∫ u in (0 : ℝ)..a, u * (u - a * theta f a) ^ 2 * deriv f u =
      weightedMeanAntideriv f a a := by
    have h_lim0 : Tendsto (weightedMeanAntideriv f a) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
      have hQ0' : ContinuousWithinAt (weightedMeanAntideriv f a) (Ici 0) 0 :=
        hQ_cont 0 self_mem_Ici
      rw [ContinuousWithinAt, hQ0] at hQ0'
      exact hQ0'.mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
    have h_lima : Tendsto (weightedMeanAntideriv f a) (nhdsWithin a (Iio a))
        (nhds (weightedMeanAntideriv f a a)) :=
      (hQ_cont.continuousAt (Ici_mem_nhds ha)).continuousWithinAt
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto ha
      (fun u hu ↦ hQ_deriv u hu.1) hi h_lim0 h_lima).trans (sub_zero _)
  rw [h_sub_eq, h_ibp, hQa]
  have ha_ne : a ≠ 0 := ha.ne'
  have hfa_ne : f a ≠ 0 := (hf_pos a ha).ne'
  have hD_ne : quadNormalizerD f a ≠ 0 := (quadNormalizerD_pos hc h0 hf_pos ha).ne'
  field_simp

end IntegralReductions

section OscillatoryCounterexamples

private noncomputable def oscFn (m : ℕ) (x : ℝ) : ℝ :=
  x ^ (1 / 2 : ℝ) * (2 + Real.sin ((x ^ m)⁻¹))

private lemma contDiffOn_oscFn (m : ℕ) :
    ContDiffOn ℝ ⊤ (oscFn m) (Ioi 0) := by
  have h1 : ContDiffOn ℝ ⊤ (fun x : ℝ ↦ x ^ (1 / 2 : ℝ)) (Ioi 0) :=
    contDiffOn_id.rpow_const_of_ne (fun _ hx ↦ ne_of_gt hx)
  have h2 : ContDiffOn ℝ ⊤ (fun x : ℝ ↦ (x ^ m)⁻¹) (Ioi 0) :=
    (contDiffOn_id.pow m).inv (fun _ hx ↦ pow_ne_zero m (ne_of_gt hx))
  have h3 : ContDiffOn ℝ ⊤ (fun x : ℝ ↦ 2 + Real.sin ((x ^ m)⁻¹)) (Ioi 0) :=
    contDiffOn_const.add (Real.contDiff_sin.comp_contDiffOn h2)
  exact h1.mul h3

private lemma oscFn_pos (m : ℕ) {x : ℝ} (hx : 0 < x) : 0 < oscFn m x := by
  refine mul_pos (Real.rpow_pos_of_pos hx _) ?_
  linarith [Real.neg_one_le_sin ((x ^ m)⁻¹)]

private lemma tendsto_oscFn_zero (m : ℕ) :
    Tendsto (oscFn m) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  have h_rpow : Tendsto (fun x : ℝ ↦ x ^ (1 / 2 : ℝ)) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ x ^ (1 / 2 : ℝ)) (nhds 0) (nhds ((0 : ℝ) ^ (1 / 2 : ℝ))) :=
      (Real.continuous_rpow_const (by norm_num)).continuousAt.tendsto
    rw [Real.zero_rpow (by norm_num)] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa [one_div] using h_rpow.const_mul 3) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    exact (oscFn_pos m hx).le
  · filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    have hsin : 2 + Real.sin ((x ^ m)⁻¹) ≤ 3 := by linarith [Real.sin_le_one ((x ^ m)⁻¹)]
    simpa [oscFn, mul_comm] using
      mul_le_mul_of_nonneg_left hsin (Real.rpow_pos_of_pos hx (1 / 2 : ℝ)).le

private lemma oscFn_deriv_lower_bound {m : ℕ} (hm : 2 ≤ m) {x : ℝ} (hx : 0 < x)
    (hcos : -Real.cos ((x ^ m)⁻¹) ≥ 1 / 2) :
    x ^ (m - 1) * deriv (oscFn m) x ≥ x ^ (-3 / 2 : ℝ) := by
  have h1 : HasDerivAt (fun t : ℝ ↦ t ^ (1 / 2 : ℝ)) ((1 / 2 : ℝ) * x ^ (1 / 2 - 1 : ℝ)) x :=
    Real.hasDerivAt_rpow_const (Or.inl hx.ne')
  have h2 : HasDerivAt (fun t : ℝ ↦ t ^ m) (m * x ^ (m - 1)) x := hasDerivAt_pow m x
  have h3 : HasDerivAt (fun t : ℝ ↦ (t ^ m)⁻¹) (-(m * x ^ (m - 1)) / (x ^ m) ^ 2) x :=
    h2.inv (pow_ne_zero m hx.ne')
  have h4 : HasDerivAt (fun t : ℝ ↦ 2 + Real.sin ((t ^ m)⁻¹))
      (Real.cos ((x ^ m)⁻¹) * (-(m * x ^ (m - 1)) / (x ^ m) ^ 2)) x := by
    simpa using ((Real.hasDerivAt_sin ((x ^ m)⁻¹)).comp x h3).const_add 2
  have hderiv : deriv (oscFn m) x =
      ((1 / 2 : ℝ) * x ^ (1 / 2 - 1 : ℝ)) * (2 + Real.sin ((x ^ m)⁻¹)) +
        x ^ (1 / 2 : ℝ) * (Real.cos ((x ^ m)⁻¹) * (-(m * x ^ (m - 1)) / (x ^ m) ^ 2)) :=
    (h1.mul h4).deriv
  have h_pos1 : 0 ≤ x ^ (m - 1) *
      (((1 / 2 : ℝ) * x ^ (1 / 2 - 1 : ℝ)) * (2 + Real.sin ((x ^ m)⁻¹))) := by
    refine mul_nonneg (pow_nonneg hx.le _) (mul_nonneg (by positivity) ?_)
    linarith [Real.neg_one_le_sin ((x ^ m)⁻¹)]
  have h_pow_eq : x ^ (m - 1) * (x ^ (1 / 2 : ℝ) * (x ^ (m - 1) / (x ^ m) ^ 2)) =
      x ^ (-3 / 2 : ℝ) := by
    have hm1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      have : 1 ≤ m := by omega
      simp [Nat.cast_sub this]
    rw [← Real.rpow_natCast x (m - 1), ← pow_mul, ← Real.rpow_natCast x (m * 2),
      ← Real.rpow_sub hx, ← Real.rpow_add hx, ← Real.rpow_add hx]
    congr 1
    rw [Nat.cast_mul, Nat.cast_ofNat, hm1]
    ring
  have h_term2 : x ^ (m - 1) *
      (x ^ (1 / 2 : ℝ) * (Real.cos ((x ^ m)⁻¹) * (-(m * x ^ (m - 1)) / (x ^ m) ^ 2))) =
      (m : ℝ) * (-Real.cos ((x ^ m)⁻¹)) * x ^ (-3 / 2 : ℝ) := by
    rw [← h_pow_eq]; ring
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have h_lower : (m : ℝ) * (-Real.cos ((x ^ m)⁻¹)) * x ^ (-3 / 2 : ℝ) ≥ x ^ (-3 / 2 : ℝ) := by
    have h1' : 1 ≤ (m : ℝ) * (-Real.cos ((x ^ m)⁻¹)) := by nlinarith
    have hrpow_pos : 0 < x ^ (-3 / 2 : ℝ) := Real.rpow_pos_of_pos hx _
    nlinarith
  rw [hderiv, mul_add, h_term2]
  linarith

private lemma neg_cos_ge_half_of_mem {k : ℕ} {t : ℝ}
    (ht1 : (2 * (k : ℝ) + 2 / 3) * Real.pi ≤ t)
    (ht2 : t ≤ (2 * (k : ℝ) + 4 / 3) * Real.pi) :
    -Real.cos t ≥ 1 / 2 := by
  set θ := t - (2 * (k : ℝ) + 1) * Real.pi
  have ht_eq : t = θ + Real.pi + (k : ℝ) * (2 * Real.pi) := by dsimp [θ]; ring
  have hcos_eq : Real.cos t = -Real.cos θ := by
    rw [ht_eq, Real.cos_add_nat_mul_two_pi, Real.cos_add_pi]
  have hθ_abs : |θ| ≤ Real.pi / 3 := by
    rw [abs_le]
    constructor <;> dsimp [θ] <;> linarith [Real.pi_pos]
  have hcos_lb : Real.cos (Real.pi / 3) ≤ Real.cos θ := by
    rw [← Real.cos_abs θ]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg θ) (by linarith [Real.pi_pos]) hθ_abs
  rw [hcos_eq]
  linarith [Real.cos_pi_div_three]

private lemma oscFn_not_intervalIntegrable {m : ℕ} (hm : 2 ≤ m) :
    ¬ IntervalIntegrable (fun u ↦ u ^ (m - 1) * deriv (oscFn m) u) volume 0 1 := by
  intro hi
  set h : ℝ → ℝ := fun u ↦ u ^ (m - 1) * deriv (oscFn m) u
  have hm_pos : (0 : ℝ) < m := by positivity
  have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hm_inv_neg : -(m : ℝ)⁻¹ < 0 := neg_lt_zero.mpr (inv_pos.mpr hm_pos)
  let t1 : ℕ → ℝ := fun k ↦ (2 * ((k + 1 : ℕ) : ℝ) + 2 / 3) * Real.pi
  let t2 : ℕ → ℝ := fun k ↦ (2 * ((k + 1 : ℕ) : ℝ) + 4 / 3) * Real.pi
  let a : ℕ → ℝ := fun k ↦ (t2 k) ^ (-(m : ℝ)⁻¹)
  let b : ℕ → ℝ := fun k ↦ (t1 k) ^ (-(m : ℝ)⁻¹)
  have ht1_gt_one : ∀ k : ℕ, 1 < t1 k := fun k ↦ by
    have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
    have hpi : 3 < Real.pi := Real.pi_gt_three
    dsimp [t1]; nlinarith
  have ht1_pos : ∀ k : ℕ, 0 < t1 k := fun k ↦ lt_trans zero_lt_one (ht1_gt_one k)
  have ht1_lt_t2 : ∀ k : ℕ, t1 k < t2 k := fun k ↦ by dsimp [t1, t2]; nlinarith
  have ht2_pos : ∀ k : ℕ, 0 < t2 k := fun k ↦ lt_trans (ht1_pos k) (ht1_lt_t2 k)
  have ha_pos : ∀ k : ℕ, 0 < a k := fun k ↦ Real.rpow_pos_of_pos (ht2_pos k) _
  have ha_lt_b : ∀ k : ℕ, a k < b k :=
    fun k ↦ Real.rpow_lt_rpow_of_neg (ht1_pos k) (ht1_lt_t2 k) hm_inv_neg
  have hb_lt_one : ∀ k : ℕ, b k < 1 :=
    fun k ↦ Real.rpow_lt_one_of_one_lt_of_neg (ht1_gt_one k) hm_inv_neg
  have hb_succ_lt_a : ∀ k : ℕ, b (k + 1) < a k := fun k ↦ by
    have ht2_lt : t2 k < t1 (k + 1) := by dsimp [t1, t2]; push_cast; nlinarith
    exact Real.rpow_lt_rpow_of_neg (ht2_pos k) ht2_lt hm_inv_neg
  have h_disj : Pairwise (fun j k : ℕ ↦ Disjoint (Ioc (a j) (b j)) (Ioc (a k) (b k))) := by
    have h_anti : ∀ j k : ℕ, j < k → b k < a j := by
      intro j k hjk
      induction k, hjk using Nat.le_induction with
      | base => exact hb_succ_lt_a j
      | succ k _ ih => exact lt_trans (lt_trans (hb_succ_lt_a k) (ha_lt_b k)) ih
    intro j k hne
    rw [Set.disjoint_left]
    intro x hxj hxk
    rcases lt_or_gt_of_ne hne with hjk | hkj
    · linarith [hxj.1, hxk.2, h_anti j k hjk]
    · linarith [hxk.1, hxj.2, h_anti k j hkj]
  have h_sub : ∀ k : ℕ, Ioc (a k) (b k) ⊆ Ioc 0 1 :=
    fun k _ hx ↦ ⟨lt_trans (ha_pos k) hx.1, le_trans hx.2 (hb_lt_one k).le⟩
  have h_step : ∀ k : ℕ,
      ENNReal.ofReal ((1 : ℝ) / (12 * m * ((k + 1 : ℕ) : ℝ))) ≤
        ∫⁻ x in Ioc (a k) (b k), ENNReal.ofReal ‖h x‖ := by
    intro k
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ (-(m : ℝ)⁻¹))
      (fun t ↦ (-(m : ℝ)⁻¹) * t ^ (-(m : ℝ)⁻¹ - 1)) (ht1_lt_t2 k)
      (continuousOn_id.rpow_const fun t ht ↦ Or.inl (lt_of_lt_of_le (ht1_pos k) ht.1).ne')
      (fun t ht ↦ Real.hasDerivAt_rpow_const (Or.inl (lt_trans (ht1_pos k) ht.1).ne'))
    have h_diff_lb : (t2 k - t1 k) / m * (t2 k) ^ (-(m : ℝ)⁻¹ - 1) ≤ b k - a k := by
      have h_mul_eq : (-(m : ℝ)⁻¹) * ξ ^ (-(m : ℝ)⁻¹ - 1) * (t2 k - t1 k) =
          (t2 k) ^ (-(m : ℝ)⁻¹) - (t1 k) ^ (-(m : ℝ)⁻¹) := by
        rw [hslope, div_mul_cancel₀ _ (sub_ne_zero.mpr (ht1_lt_t2 k).ne')]
      have h1 : b k - a k = (t2 k - t1 k) / m * ξ ^ (-(m : ℝ)⁻¹ - 1) := by
        dsimp [a, b]
        calc
          (t1 k) ^ (-(m : ℝ)⁻¹) - (t2 k) ^ (-(m : ℝ)⁻¹)
            = -((t2 k) ^ (-(m : ℝ)⁻¹) - (t1 k) ^ (-(m : ℝ)⁻¹)) := by ring
          _ = -((-(m : ℝ)⁻¹) * ξ ^ (-(m : ℝ)⁻¹ - 1) * (t2 k - t1 k)) := by rw [h_mul_eq]
          _ = (t2 k - t1 k) / m * ξ ^ (-(m : ℝ)⁻¹ - 1) := by ring
      rw [h1]
      refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (sub_nonneg.mpr (ht1_lt_t2 k).le) hm_pos.le)
      exact Real.rpow_le_rpow_of_nonpos (lt_trans (ht1_pos k) hξ.1) hξ.2.le
        (by linarith [inv_pos.mpr hm_pos])
    have h_prod_lb :
        (1 : ℝ) / (12 * m * ((k + 1 : ℕ) : ℝ)) ≤ (b k - a k) * (b k) ^ (-3 / 2 : ℝ) := by
      have hb_pow : (b k) ^ (-3 / 2 : ℝ) = (t1 k) ^ (3 / (2 * (m : ℝ))) := by
        dsimp [b]; rw [← Real.rpow_mul (ht1_pos k).le]; congr 1; field_simp
      have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
      have ht2_le_2t1 : t2 k ≤ 2 * t1 k := by dsimp [t1, t2]; nlinarith
      have ht1_rpow : (1 / 2 : ℝ) * (t2 k) ^ (3 / (2 * (m : ℝ))) ≤
          (t1 k) ^ (3 / (2 * (m : ℝ))) := by
        have h_half : ((1 / 2 : ℝ) * t2 k) ^ (3 / (2 * (m : ℝ))) ≤
            (t1 k) ^ (3 / (2 * (m : ℝ))) :=
          Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
        have h_half_lb : (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) ^ (3 / (2 * (m : ℝ))) := by
          have hexp : (3 / (2 * (m : ℝ))) ≤ 1 := by
            have : (2 : ℝ) ≤ m := by exact_mod_cast hm
            rw [div_le_one (by positivity)]; linarith
          simpa using Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hexp
        rw [Real.mul_rpow (by norm_num) (ht2_pos k).le] at h_half
        nlinarith [Real.rpow_pos_of_pos (ht2_pos k) (3 / (2 * (m : ℝ)))]
      have ht2_comb : (t2 k)⁻¹ ≤ (t2 k) ^ (-(m : ℝ)⁻¹ - 1) * (t2 k) ^ (3 / (2 * (m : ℝ))) := by
        rw [← Real.rpow_add (ht2_pos k), ← Real.rpow_neg_one]
        refine Real.rpow_le_rpow_of_exponent_le (lt_trans (ht1_gt_one k) (ht1_lt_t2 k)).le ?_
        have h_eq : -(m : ℝ)⁻¹ - 1 + 3 / (2 * (m : ℝ)) = -1 + 1 / (2 * (m : ℝ)) := by
          field_simp; ring
        rw [h_eq]
        linarith [show (0 : ℝ) < 1 / (2 * (m : ℝ)) by positivity]
      have ht2_ub : t2 k ≤ 4 * ((k + 1 : ℕ) : ℝ) * Real.pi := by dsimp [t2]; nlinarith
      have h_pi_sub : t2 k - t1 k = (2 / 3 : ℝ) * Real.pi := by dsimp [t1, t2]; ring
      have hpi_ne : Real.pi ≠ 0 := hpi_pos.ne'
      have hk_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hc1 : (0 : ℝ) ≤ (2 / 3 : ℝ) * Real.pi / m := by positivity
      have hc2 : (0 : ℝ) ≤ (t2 k - t1 k) / m :=
        div_nonneg (sub_nonneg.mpr (ht1_lt_t2 k).le) hm_pos.le
      calc
        (1 : ℝ) / (12 * m * ((k + 1 : ℕ) : ℝ))
          = ((2 / 3 : ℝ) * Real.pi / m) *
              ((1 / 2 : ℝ) * (4 * ((k + 1 : ℕ) : ℝ) * Real.pi)⁻¹) := by field_simp; ring
        _ ≤ ((t2 k - t1 k) / m) * ((1 / 2 : ℝ) * (t2 k)⁻¹) := by
              rw [h_pi_sub]
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (inv_anti₀ (ht2_pos k) ht2_ub) (by norm_num)) hc1
        _ ≤ ((t2 k - t1 k) / m) * ((1 / 2 : ℝ) *
              ((t2 k) ^ (-(m : ℝ)⁻¹ - 1) * (t2 k) ^ (3 / (2 * (m : ℝ))))) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left ht2_comb (by norm_num)) hc2
        _ = ((t2 k - t1 k) / m * (t2 k) ^ (-(m : ℝ)⁻¹ - 1)) *
              ((1 / 2 : ℝ) * (t2 k) ^ (3 / (2 * (m : ℝ)))) := by ring
        _ ≤ (b k - a k) * (t1 k) ^ (3 / (2 * (m : ℝ))) :=
              mul_le_mul h_diff_lb ht1_rpow (by positivity) (sub_nonneg.mpr (ha_lt_b k).le)
        _ = (b k - a k) * (b k) ^ (-3 / 2 : ℝ) := by rw [hb_pow]
    have h_pt : ∀ x ∈ Ioc (a k) (b k),
        ENNReal.ofReal ((b k) ^ (-3 / 2 : ℝ)) ≤ ENNReal.ofReal ‖h x‖ := by
      intro x hx
      have hx_pos : 0 < x := lt_trans (ha_pos k) hx.1
      have hat : (a k) ^ m = (t2 k)⁻¹ := by
        dsimp [a]; rw [← Real.rpow_natCast, ← Real.rpow_mul (ht2_pos k).le, neg_mul,
          inv_mul_cancel₀ hm_ne, Real.rpow_neg_one]
      have hbt : (b k) ^ m = (t1 k)⁻¹ := by
        dsimp [b]; rw [← Real.rpow_natCast, ← Real.rpow_mul (ht1_pos k).le, neg_mul,
          inv_mul_cancel₀ hm_ne, Real.rpow_neg_one]
      have ht1_le : t1 k ≤ (x ^ m)⁻¹ := by
        rw [← inv_inv (t1 k), ← hbt]
        exact inv_anti₀ (pow_pos hx_pos m) (pow_le_pow_left₀ hx_pos.le hx.2 m)
      have ht2_ge : (x ^ m)⁻¹ ≤ t2 k := by
        rw [← inv_inv (t2 k), ← hat]
        exact inv_anti₀ (pow_pos (ha_pos k) m) (pow_lt_pow_left₀ hx.1 (ha_pos k).le (by omega)).le
      have h_deriv_lb : (b k) ^ (-3 / 2 : ℝ) ≤ h x :=
        le_trans (Real.rpow_le_rpow_of_nonpos hx_pos hx.2 (by norm_num))
          (oscFn_deriv_lower_bound hm hx_pos (neg_cos_ge_half_of_mem ht1_le ht2_ge))
      exact ENNReal.ofReal_le_ofReal (le_trans h_deriv_lb (le_abs_self (h x)))
    have h_int_lb : ENNReal.ofReal ((b k) ^ (-3 / 2 : ℝ)) * ENNReal.ofReal (b k - a k) ≤
        ∫⁻ x in Ioc (a k) (b k), ENNReal.ofReal ‖h x‖ := by
      have h_const : ∫⁻ _ in Ioc (a k) (b k), ENNReal.ofReal ((b k) ^ (-3 / 2 : ℝ)) =
          ENNReal.ofReal ((b k) ^ (-3 / 2 : ℝ)) * ENNReal.ofReal (b k - a k) := by
        rw [setLIntegral_const, Real.volume_Ioc]
      rw [← h_const]
      exact setLIntegral_mono' measurableSet_Ioc h_pt
    have h_mul_eq : ENNReal.ofReal ((b k) ^ (-3 / 2 : ℝ)) * ENNReal.ofReal (b k - a k) =
        ENNReal.ofReal ((b k - a k) * (b k) ^ (-3 / 2 : ℝ)) := by
      rw [← ENNReal.ofReal_mul (Real.rpow_pos_of_pos (lt_trans (ha_pos k) (ha_lt_b k)) _).le,
        mul_comm]
    exact (ENNReal.ofReal_le_ofReal h_prod_lb).trans (h_mul_eq ▸ h_int_lb)
  have hi_on : IntegrableOn h (Ioc 0 1) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hi
  have h_fin : (∫⁻ x in Ioc 0 1, ENNReal.ofReal ‖h x‖) < ⊤ := hi_on.norm.lintegral_lt_top
  have h_sum_le : ∀ N : ℕ,
      ENNReal.ofReal ((1 / (12 * (m : ℝ))) * ∑ k ∈ Finset.range N, (1 : ℝ) / ((k : ℝ) + 1)) ≤
        ∫⁻ x in Ioc 0 1, ENNReal.ofReal ‖h x‖ := by
    intro N
    have h_bi : (∫⁻ x in ⋃ k ∈ Finset.range N, Ioc (a k) (b k), ENNReal.ofReal ‖h x‖) =
        ∑ k ∈ Finset.range N, ∫⁻ x in Ioc (a k) (b k), ENNReal.ofReal ‖h x‖ :=
      lintegral_biUnion_finset (h_disj.set_pairwise _)
        (fun k _ ↦ measurableSet_Ioc) _
    have h_ofReal_sum :
        ENNReal.ofReal ((1 / (12 * (m : ℝ))) * ∑ k ∈ Finset.range N, (1 : ℝ) / ((k : ℝ) + 1)) =
          ∑ k ∈ Finset.range N, ENNReal.ofReal ((1 : ℝ) / (12 * m * ((k + 1 : ℕ) : ℝ))) := by
      rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg]
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hk_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        congr 1; push_cast; field_simp
      · intro k _; positivity
    rw [h_ofReal_sum]
    exact (Finset.sum_le_sum fun k _ ↦ h_step k).trans
      (h_bi ▸ lintegral_mono_set (Set.iUnion₂_subset fun k _ ↦ h_sub k))
  set M : ℝ := (∫⁻ x in Ioc 0 1, ENNReal.ofReal ‖h x‖).toReal
  have hM : ENNReal.ofReal M = ∫⁻ x in Ioc 0 1, ENNReal.ofReal ‖h x‖ :=
    ENNReal.ofReal_toReal h_fin.ne
  have h_tendsto : Tendsto
      (fun N : ℕ ↦ (1 / (12 * (m : ℝ))) * ∑ k ∈ Finset.range N, (1 : ℝ) / ((k : ℝ) + 1))
      atTop atTop :=
    Tendsto.const_mul_atTop (by positivity) Real.tendsto_sum_range_one_div_nat_succ_atTop
  obtain ⟨N, hN⟩ := (tendsto_atTop_atTop.mp h_tendsto) (M + 1)
  have h_le_M : (1 / (12 * (m : ℝ))) * ∑ k ∈ Finset.range N, (1 : ℝ) / ((k : ℝ) + 1) ≤ M := by
    have h1 := h_sum_le N
    rw [← hM, ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg] at h1
    exact h1
  linarith [hN N le_rfl]

/-- Smooth positive function $f_1(x) = x^{1/2}(2 + \sin(x^{-2}))$ with $f_1(0^+) = 0$ for which
$u \mapsto u f_1'(u)$ fails to be interval integrable on $[0, 1]$, showing that
$\int_0^1 g_a(s) E(as)\,ds$ exists only as an improper integral $\lim_{\delta \to 0^+}$ in
general. -/
theorem oscillatoryCounterexample1 :
    ∃ f : ℝ → ℝ, ContDiffOn ℝ ⊤ f (Ioi 0) ∧
      Tendsto f (nhdsWithin 0 (Ioi 0)) (nhds 0) ∧
      (∀ x > 0, 0 < f x) ∧
      ¬ IntervalIntegrable (fun u ↦ u * deriv f u) volume 0 1 := by
  refine ⟨oscFn 2, contDiffOn_oscFn 2, tendsto_oscFn_zero 2, fun _ hx ↦ oscFn_pos 2 hx, ?_⟩
  simpa using oscFn_not_intervalIntegrable (m := 2) le_rfl

/-- Smooth positive function $f_2(x) = x^{1/2}(2 + \sin(x^{-3}))$ with $f_2(0^+) = 0$ for which
$u \mapsto u^2 f_2'(u)$ fails to be interval integrable on $[0, 1]$, showing that
$\int_0^1 s g_a(s) E(as)\,ds$ exists only as an improper integral $\lim_{\delta \to 0^+}$ in
general. -/
theorem oscillatoryCounterexample2 :
    ∃ f : ℝ → ℝ, ContDiffOn ℝ ⊤ f (Ioi 0) ∧
      Tendsto f (nhdsWithin 0 (Ioi 0)) (nhds 0) ∧
      (∀ x > 0, 0 < f x) ∧
      ¬ IntervalIntegrable (fun u ↦ u ^ 2 * deriv f u) volume 0 1 := by
  refine ⟨oscFn 3, contDiffOn_oscFn 3, tendsto_oscFn_zero 3, fun _ hx ↦ oscFn_pos 3 hx, ?_⟩
  simpa using oscFn_not_intervalIntegrable (m := 3) (by omega)

end OscillatoryCounterexamples

end Papers.arxiv_2510_22428
