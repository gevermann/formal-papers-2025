module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Bakary Junior Siriki, Adama Coulibaly,
   "Boundary Stabilization of a Degenerate Euler-Bernoulli Beam under Axial Force and Time
   Delay", arXiv:2512.18179 (v1), https://arxiv.org/abs/2512.18179. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Distribution.TestFunction
public import TauCeti.Analysis.Sobolev.W1p.Interval.Representative
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.Analysis.Distribution.DuBoisReymond
import TauCeti.Analysis.Sobolev.W1p.Interval.AbsolutelyContinuous
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Transport Delay, Control Gains, and Resolvent ODE on `(0, 1)`

Boundary control gain admissibility conditions, auxiliary transport delay representation, Sobolev
integration-by-parts and exponential weight bounds on `H¹(0, 1)`, unique `H¹(0, 1)` Duhamel
solution of the transport resolvent ODE, and one-dimensional distributional second-derivative affine
characterization with Hermite cubic test polynomials for `arXiv:2512.18179v1` under standard Lean
axioms (`a2.tex`, `eq:4`, `eq:17`–`eq:18`, `eq:24a`, `eq:26`–`eq:31`, `eq:36`–`eq:41`, `eq:55`,
`eq:66`–`eq:68`, `eq:89`–`eq:90`; note `e^{-r}` in `eq:31` is a print typo for `e^{-τ}`).
-/

public section
noncomputable section
namespace Papers.arxiv_2512_18179

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ContDiff Distributions ENNReal Interval Topology

/-- Admissibility conditions on the boundary feedback gains `κ_r, κ_v, κ_b, κ_a, κ_d`, delay `τ`,
and Lyapunov transport weight `γ`. -/
def IsAdmissibleControlGains (κ_r κ_v κ_b κ_a κ_d τ γ : ℝ) : Prop :=
  0 ≤ κ_r ∧ 0 ≤ κ_v ∧ 0 ≤ κ_b ∧ 0 < κ_a ∧ κ_d ≠ 0 ∧ 0 < τ ∧
    |κ_d| < κ_v ∧ |κ_d| < γ ∧ γ < 2 * κ_v - |κ_d|
/-- Definitional expansion of `IsAdmissibleControlGains`. -/
theorem isAdmissibleControlGains_def : IsAdmissibleControlGains = fun κ_r κ_v κ_b κ_a κ_d τ γ ↦
    0 ≤ κ_r ∧ 0 ≤ κ_v ∧ 0 ≤ κ_b ∧ 0 < κ_a ∧ κ_d ≠ 0 ∧ 0 < τ ∧
      |κ_d| < κ_v ∧ |κ_d| < γ ∧ γ < 2 * κ_v - |κ_d| := by rfl
/-- Pointwise characterization of `IsAdmissibleControlGains`. -/
@[simp, grind =] theorem isAdmissibleControlGains_iff {κ_r κ_v κ_b κ_a κ_d τ γ : ℝ} :
    IsAdmissibleControlGains κ_r κ_v κ_b κ_a κ_d τ γ ↔
      0 ≤ κ_r ∧ 0 ≤ κ_v ∧ 0 ≤ κ_b ∧ 0 < κ_a ∧ κ_d ≠ 0 ∧ 0 < τ ∧
        |κ_d| < κ_v ∧ |κ_d| < γ ∧ γ < 2 * κ_v - |κ_d| := by rfl
/-- Under `IsAdmissibleControlGains`, the velocity feedback gain `κ_v` is strictly positive. -/
theorem IsAdmissibleControlGains.κ_v_pos {κ_r κ_v κ_b κ_a κ_d τ γ : ℝ}
    (h : IsAdmissibleControlGains κ_r κ_v κ_b κ_a κ_d τ γ) : 0 < κ_v :=
  lt_of_le_of_lt (abs_nonneg κ_d) h.2.2.2.2.2.2.1
/-- Under `IsAdmissibleControlGains`, the transport energy weight `γ` is strictly positive. -/
theorem IsAdmissibleControlGains.γ_pos {κ_r κ_v κ_b κ_a κ_d τ γ : ℝ}
    (h : IsAdmissibleControlGains κ_r κ_v κ_b κ_a κ_d τ γ) : 0 < γ :=
  lt_of_le_of_lt (abs_nonneg κ_d) h.2.2.2.2.2.2.2.1
/-- Under `IsAdmissibleControlGains`, `γ - |κ_d| > 0`. -/
theorem IsAdmissibleControlGains.γ_sub_abs_pos {κ_r κ_v κ_b κ_a κ_d τ γ : ℝ}
    (h : IsAdmissibleControlGains κ_r κ_v κ_b κ_a κ_d τ γ) : 0 < γ - |κ_d| :=
  sub_pos.mpr h.2.2.2.2.2.2.2.1
/-- Under `IsAdmissibleControlGains`, `2 * κ_v - γ - |κ_d| > 0`. -/
theorem IsAdmissibleControlGains.two_mul_κ_v_sub_γ_sub_abs_pos {κ_r κ_v κ_b κ_a κ_d τ γ : ℝ}
    (h : IsAdmissibleControlGains κ_r κ_v κ_b κ_a κ_d τ γ) : 0 < 2 * κ_v - γ - |κ_d| := by
  linarith [h.2.2.2.2.2.2.2.2]

/-- Boundary energy dissipation constant `min κ_a (min ((γ - |κ_d|) / 2) (κ_v - (γ + |κ_d|) / 2))`.
-/
def dissipationConst (κ_v κ_d κ_a γ : ℝ) : ℝ :=
  min κ_a (min ((γ - |κ_d|) / 2) (κ_v - (γ + |κ_d|) / 2))
/-- Definitional formula for `dissipationConst`. -/
theorem dissipationConst_def : dissipationConst = fun κ_v κ_d κ_a γ ↦
    min κ_a (min ((γ - |κ_d|) / 2) (κ_v - (γ + |κ_d|) / 2)) := by rfl
/-- Evaluation formula for `dissipationConst`. -/
@[simp, grind =] theorem dissipationConst_apply (κ_v κ_d κ_a γ : ℝ) :
    dissipationConst κ_v κ_d κ_a γ =
      min κ_a (min ((γ - |κ_d|) / 2) (κ_v - (γ + |κ_d|) / 2)) := by rfl
/-- Under `IsAdmissibleControlGains`, `dissipationConst` is strictly positive. -/
theorem IsAdmissibleControlGains.dissipationConst_pos {κ_r κ_v κ_b κ_a κ_d τ γ : ℝ}
    (h : IsAdmissibleControlGains κ_r κ_v κ_b κ_a κ_d τ γ) :
    0 < dissipationConst κ_v κ_d κ_a γ := by
  rw [dissipationConst_apply]
  exact lt_min h.2.2.2.1 (lt_min (by linarith [h.γ_sub_abs_pos])
    (by linarith [h.two_mul_κ_v_sub_γ_sub_abs_pos]))

/-- Separated Young inequality bound on the boundary dissipation quadratic form. -/
theorem boundary_dissipation_quadratic_le_separated (κ_v κ_d κ_a γ w₀ w₁ v₁ : ℝ) :
    -(κ_v - γ / 2) * w₀ ^ 2 - (γ / 2) * w₁ ^ 2 - κ_d * w₀ * w₁ - κ_a * v₁ ^ 2 ≤
      -(κ_v - (γ + |κ_d|) / 2) * w₀ ^ 2 - ((γ - |κ_d|) / 2) * w₁ ^ 2 - κ_a * v₁ ^ 2 := by
  have habs : -κ_d * w₀ * w₁ ≤ |κ_d| * |w₀| * |w₁| :=
    (le_abs_self _).trans_eq (by rw [abs_mul, abs_mul, abs_neg])
  have hyoung : 2 * (|w₀| * |w₁|) ≤ w₀ ^ 2 + w₁ ^ 2 := by
    nlinarith [sq_nonneg (|w₀| - |w₁|), sq_abs w₀, sq_abs w₁]
  linarith [mul_le_mul_of_nonneg_left hyoung (abs_nonneg κ_d)]

/-- Quadratic boundary dissipation inequality bounding the coupled boundary terms by
`-dissipationConst κ_v κ_d κ_a γ * (w₀ ^ 2 + w₁ ^ 2 + v₁ ^ 2)`. -/
theorem boundary_dissipation_quadratic_le (κ_v κ_d κ_a γ w₀ w₁ v₁ : ℝ) :
    -(κ_v - γ / 2) * w₀ ^ 2 - (γ / 2) * w₁ ^ 2 - κ_d * w₀ * w₁ - κ_a * v₁ ^ 2 ≤
      -dissipationConst κ_v κ_d κ_a γ * (w₀ ^ 2 + w₁ ^ 2 + v₁ ^ 2) := by
  have hsep := boundary_dissipation_quadratic_le_separated κ_v κ_d κ_a γ w₀ w₁ v₁
  have hc1 : dissipationConst κ_v κ_d κ_a γ ≤ κ_a := by
    rw [dissipationConst_apply]; exact min_le_left _ _
  have hc2 : dissipationConst κ_v κ_d κ_a γ ≤ (γ - |κ_d|) / 2 := by
    rw [dissipationConst_apply]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hc3 : dissipationConst κ_v κ_d κ_a γ ≤ κ_v - (γ + |κ_d|) / 2 := by
    rw [dissipationConst_apply]; exact (min_le_right _ _).trans (min_le_right _ _)
  nlinarith [sq_nonneg w₀, sq_nonneg w₁, sq_nonneg v₁]

/-- Under `IsAdmissibleControlGains`, the boundary dissipation quadratic form is nonpositive. -/
theorem IsAdmissibleControlGains.boundary_dissipation_quadratic_nonpos
    {κ_r κ_v κ_b κ_a κ_d τ γ : ℝ} (h : IsAdmissibleControlGains κ_r κ_v κ_b κ_a κ_d τ γ)
    (w₀ w₁ v₁ : ℝ) :
    -(κ_v - γ / 2) * w₀ ^ 2 - (γ / 2) * w₁ ^ 2 - κ_d * w₀ * w₁ - κ_a * v₁ ^ 2 ≤ 0 :=
  (boundary_dissipation_quadratic_le κ_v κ_d κ_a γ w₀ w₁ v₁).trans
    (by nlinarith [h.dissipationConst_pos.le, sq_nonneg w₀, sq_nonneg w₁, sq_nonneg v₁])

/-- First resolvent boundary constant `Λ₁ = κ_v + κ_b + κ_d e^{-τ}`. -/
def resolventLambda1 (κ_v κ_b κ_d τ : ℝ) : ℝ := κ_v + κ_b + κ_d * Real.exp (-τ)
/-- Definitional formula for `resolventLambda1`. -/
theorem resolventLambda1_def :
    resolventLambda1 = fun κ_v κ_b κ_d τ ↦ κ_v + κ_b + κ_d * Real.exp (-τ) := by rfl
/-- Evaluation formula for `resolventLambda1`. -/
@[simp, grind =] theorem resolventLambda1_apply (κ_v κ_b κ_d τ : ℝ) :
    resolventLambda1 κ_v κ_b κ_d τ = κ_v + κ_b + κ_d * Real.exp (-τ) := by rfl

/-- Second resolvent boundary constant `Λ₂ = κ_r + κ_a`. -/
def resolventLambda2 (κ_r κ_a : ℝ) : ℝ := κ_r + κ_a
/-- Definitional formula for `resolventLambda2`. -/
theorem resolventLambda2_def : resolventLambda2 = fun κ_r κ_a ↦ κ_r + κ_a := by rfl
/-- Evaluation formula for `resolventLambda2`. -/
@[simp, grind =] theorem resolventLambda2_apply (κ_r κ_a : ℝ) :
    resolventLambda2 κ_r κ_a = κ_r + κ_a := by rfl

/-- Under `IsAdmissibleControlGains`, `resolventLambda1` is strictly positive. -/
theorem IsAdmissibleControlGains.resolventLambda1_pos {κ_r κ_v κ_b κ_a κ_d τ γ : ℝ}
    (h : IsAdmissibleControlGains κ_r κ_v κ_b κ_a κ_d τ γ) :
    0 < resolventLambda1 κ_v κ_b κ_d τ := by
  rw [resolventLambda1_apply]
  have hexp_lt : Real.exp (-τ) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr h.2.2.2.2.2.1)
  have hkd := mul_le_mul_of_nonneg_right (neg_abs_le κ_d) (Real.exp_pos (-τ)).le
  nlinarith [abs_pos.mpr h.2.2.2.2.1, h.2.2.1, h.2.2.2.2.2.2.1]
/-- Under `IsAdmissibleControlGains`, `resolventLambda2` is strictly positive. -/
theorem IsAdmissibleControlGains.resolventLambda2_pos {κ_r κ_v κ_b κ_a κ_d τ γ : ℝ}
    (h : IsAdmissibleControlGains κ_r κ_v κ_b κ_a κ_d τ γ) :
    0 < resolventLambda2 κ_r κ_a := by rw [resolventLambda2_apply]; linarith [h.1, h.2.2.2.1]

/-- Auxiliary transport function `w(s, t) = z(t - s τ)` along `s ∈ [0, 1]`. -/
def delayTransport (τ : ℝ) (z : ℝ → ℝ) (s t : ℝ) : ℝ := z (t - s * τ)
/-- Definitional formula for `delayTransport`. -/
theorem delayTransport_def (τ : ℝ) (z : ℝ → ℝ) :
    delayTransport τ z = fun s t ↦ z (t - s * τ) := by rfl
/-- Pointwise evaluation formula for `delayTransport`. -/
@[grind =] theorem delayTransport_apply (τ : ℝ) (z : ℝ → ℝ) (s t : ℝ) :
    delayTransport τ z s t = z (t - s * τ) := by rfl
/-- Inflow trace of `delayTransport` at `s = 0`: `w(0, t) = z(t)`. -/
@[simp] theorem delayTransport_zero_left (τ : ℝ) (z : ℝ → ℝ) (t : ℝ) :
    delayTransport τ z 0 t = z t := by simp [delayTransport_apply]
/-- Outflow trace of `delayTransport` at `s = 1`: `w(1, t) = z(t - τ)`. -/
@[simp] theorem delayTransport_one_left (τ : ℝ) (z : ℝ → ℝ) (t : ℝ) :
    delayTransport τ z 1 t = z (t - τ) := by simp [delayTransport_apply]
/-- Initial profile of `delayTransport` at `t = 0`: `w(s, 0) = z(-s τ)`. -/
@[simp] theorem delayTransport_zero_right (τ : ℝ) (z : ℝ → ℝ) (s : ℝ) :
    delayTransport τ z s 0 = z (-s * τ) := by rw [delayTransport_apply]; ring_nf

/-- Time derivative of `delayTransport τ z s` when `z` is differentiable at `t - s * τ`. -/
theorem hasDerivAt_delayTransport_time {τ : ℝ} {z : ℝ → ℝ} {s t : ℝ}
    (hz : DifferentiableAt ℝ z (t - s * τ)) :
    HasDerivAt (fun t' ↦ delayTransport τ z s t') (deriv z (t - s * τ)) t := by
  have hcomp : HasDerivAt (fun t' ↦ z (t' - s * τ)) (deriv z (t - s * τ) * 1) t :=
    HasDerivAt.comp t hz.hasDerivAt ((hasDerivAt_id t).sub_const (s * τ))
  simpa only [delayTransport_apply, mul_one] using hcomp

/-- Transport-coordinate derivative of `s' ↦ delayTransport τ z s' t` when `z` is differentiable at
`t - s * τ`. -/
theorem hasDerivAt_delayTransport_space {τ : ℝ} {z : ℝ → ℝ} {s t : ℝ}
    (hz : DifferentiableAt ℝ z (t - s * τ)) :
    HasDerivAt (fun s' ↦ delayTransport τ z s' t) (-τ * deriv z (t - s * τ)) s := by
  have hinner : HasDerivAt (fun s' : ℝ ↦ t - s' * τ) (-τ) s := by
    simpa using ((hasDerivAt_id s).mul_const τ).const_sub t
  have hcomp : HasDerivAt (fun s' ↦ z (t - s' * τ)) (deriv z (t - s * τ) * (-τ)) s :=
    HasDerivAt.comp s hz.hasDerivAt hinner
  simpa only [delayTransport_apply, mul_comm] using hcomp

/-- Classical transport PDE `τ ∂_t w(s, t) + ∂_s w(s, t) = 0` satisfied by `delayTransport τ z`. -/
theorem delayTransport_pde {τ : ℝ} {z : ℝ → ℝ} {s t : ℝ}
    (hz : DifferentiableAt ℝ z (t - s * τ)) :
    τ * deriv (fun t' ↦ delayTransport τ z s t') t +
      deriv (fun s' ↦ delayTransport τ z s' t) s = 0 := by
  rw [(hasDerivAt_delayTransport_time hz).deriv, (hasDerivAt_delayTransport_space hz).deriv]; ring

/-- Left endpoint trace `w(0)` of `w ∈ H¹(0, 1)` via its canonical continuous representative. -/
def wRep0 (w : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2) : ℝ :=
  TauCeti.W1p.intervalRepresentativeL zero_lt_one w ⟨0, left_mem_Icc.mpr zero_le_one⟩
/-- Definitional formula for `wRep0`. -/
theorem wRep0_def : wRep0 = fun w ↦
    TauCeti.W1p.intervalRepresentativeL zero_lt_one w ⟨0, left_mem_Icc.mpr zero_le_one⟩ := by rfl
/-- Pointwise evaluation formula for `wRep0`. -/
@[grind =] theorem wRep0_apply (w : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2) : wRep0 w =
    TauCeti.W1p.intervalRepresentativeL zero_lt_one w ⟨0, left_mem_Icc.mpr zero_le_one⟩ := by rfl
/-- Left endpoint trace of `0` vanishes. -/
@[simp] theorem wRep0_zero : wRep0 0 = 0 := by simp [wRep0_apply]
/-- Additivity of the left endpoint trace `wRep0`. -/
@[simp] theorem wRep0_add (u v : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2) :
    wRep0 (u + v) = wRep0 u + wRep0 v := by simp [wRep0_apply]
/-- Subtraction formula for the left endpoint trace `wRep0`. -/
@[simp] theorem wRep0_sub (u v : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2) :
    wRep0 (u - v) = wRep0 u - wRep0 v := by simp [wRep0_apply]
/-- Scalar-multiplication formula for the left endpoint trace `wRep0`. -/
@[simp] theorem wRep0_smul (c : ℝ) (w : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2) :
    wRep0 (c • w) = c * wRep0 w := by simp [wRep0_apply]

/-- Right endpoint trace `w(1)` of `w ∈ H¹(0, 1)` via its canonical continuous representative. -/
def wRep1 (w : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2) : ℝ :=
  TauCeti.W1p.intervalRepresentativeL zero_lt_one w ⟨1, right_mem_Icc.mpr zero_le_one⟩
/-- Definitional formula for `wRep1`. -/
theorem wRep1_def : wRep1 = fun w ↦
    TauCeti.W1p.intervalRepresentativeL zero_lt_one w ⟨1, right_mem_Icc.mpr zero_le_one⟩ := by rfl
/-- Pointwise evaluation formula for `wRep1`. -/
@[grind =] theorem wRep1_apply (w : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2) : wRep1 w =
    TauCeti.W1p.intervalRepresentativeL zero_lt_one w ⟨1, right_mem_Icc.mpr zero_le_one⟩ := by rfl
/-- Right endpoint trace of `0` vanishes. -/
@[simp] theorem wRep1_zero : wRep1 0 = 0 := by simp [wRep1_apply]
/-- Additivity of the right endpoint trace `wRep1`. -/
@[simp] theorem wRep1_add (u v : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2) :
    wRep1 (u + v) = wRep1 u + wRep1 v := by simp [wRep1_apply]
/-- Subtraction formula for the right endpoint trace `wRep1`. -/
@[simp] theorem wRep1_sub (u v : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2) :
    wRep1 (u - v) = wRep1 u - wRep1 v := by simp [wRep1_apply]
/-- Scalar-multiplication formula for the right endpoint trace `wRep1`. -/
@[simp] theorem wRep1_smul (c : ℝ) (w : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2) :
    wRep1 (c • w) = c * wRep1 w := by simp [wRep1_apply]

/-- Integration-by-parts identity `∫_0^1 w(s) w'(s) ds = (w(1)² - w(0)²) / 2` for `w ∈ H¹(0, 1)`. -/
theorem integral_transport_mul_gradient
    (w : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2) :
    ∫ s in Ioo (0 : ℝ) 1, TauCeti.W1p.value w s * TauCeti.W1p.gradient w s =
      ((wRep1 w) ^ 2 - (wRep0 w) ^ 2) / 2 := by
  have hibp := TauCeti.W1p.integral_intervalRepresentativeL_mul_gradient_eq_sub zero_lt_one w w
  rw [TauCeti.W1p.intervalTraceL_apply] at hibp; dsimp only at hibp
  rw [← wRep0_apply, ← wRep1_apply] at hibp
  have hcomm : (∫ s in (0 : ℝ)..1, TauCeti.W1p.gradient w s *
      TauCeti.W1p.intervalRepresentativeL zero_lt_one w (projIcc 0 1 zero_le_one s)) =
      ∫ s in (0 : ℝ)..1,
        TauCeti.W1p.intervalRepresentativeL zero_lt_one w (projIcc 0 1 zero_le_one s) *
          TauCeti.W1p.gradient w s := intervalIntegral.integral_congr fun _ _ ↦ mul_comm _ _
  have hval : (∫ s in Ioo (0 : ℝ) 1, TauCeti.W1p.value w s * TauCeti.W1p.gradient w s) =
      ∫ s in (0 : ℝ)..1,
        TauCeti.W1p.intervalRepresentativeL zero_lt_one w (projIcc 0 1 zero_le_one s) *
          TauCeti.W1p.gradient w s := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    exact integral_congr_ae
      ((TauCeti.W1p.value_ae_eq_intervalRepresentativeL zero_lt_one w).mono fun s hs ↦ by
        dsimp only; rw [hs])
  linarith

/-- Exponentially weighted integration-by-parts identity on `H¹(0, 1)`:
`-2 ∫_0^1 e^{-2 τ s} w(s) w'(s) ds = w(0)² - e^{-2 τ} w(1)² - 2 τ ∫_0^1 e^{-2 τ s} w(s)² ds`. -/
theorem integral_exp_mul_transport_mul_gradient (τ : ℝ)
    (w : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2) :
    -2 * ∫ s in Ioo (0 : ℝ) 1,
        Real.exp (-2 * τ * s) * TauCeti.W1p.value w s * TauCeti.W1p.gradient w s =
      (wRep0 w) ^ 2 - Real.exp (-2 * τ) * (wRep1 w) ^ 2 -
        2 * τ * ∫ s in Ioo (0 : ℝ) 1, Real.exp (-2 * τ * s) * (TauCeti.W1p.value w s) ^ 2 := by
  let W : ℝ → ℝ :=
    fun s ↦ TauCeti.W1p.intervalRepresentativeL zero_lt_one w (projIcc 0 1 zero_le_one s)
  have hW_ac : AbsolutelyContinuousOnInterval W 0 1 :=
    TauCeti.W1p.absolutelyContinuousOnInterval_intervalRepresentativeL zero_lt_one w
  have hW_sq_ac : AbsolutelyContinuousOnInterval (fun s ↦ (W s) ^ 2) 0 1 :=
    hW_ac.comp_of_contDiffAt (fun _ _ ↦ (contDiff_id.pow 2).contDiffAt)
  have hW_sq_deriv : ∀ᵐ s, s ∈ uIoc (0 : ℝ) 1 →
      HasDerivAt (fun r ↦ (W r) ^ 2) (2 * W s * TauCeti.W1p.gradient w s) s := by
    filter_upwards [TauCeti.W1p.ae_hasDerivAt_intervalRepresentativeL zero_lt_one w] with s hs hm
    exact (HasDerivAt.comp s (by simpa using hasDerivAt_pow 2 (W s) :
      HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * W s) (W s)) (hs hm)).congr_deriv (by ring)
  have hexp_ac : AbsolutelyContinuousOnInterval (fun s : ℝ ↦ Real.exp (-2 * τ * s)) 0 1 :=
    ((contDiff_const.mul contDiff_id).exp).contDiffOn.absolutelyContinuousOnInterval
  have hexp_deriv : ∀ s : ℝ,
      HasDerivAt (fun r : ℝ ↦ Real.exp (-2 * τ * r)) (-2 * τ * Real.exp (-2 * τ * s)) s := fun s ↦
    by simpa only [mul_comm] using (by simpa using (hasDerivAt_id s).const_mul (-2 * τ) :
      HasDerivAt (fun r : ℝ ↦ -2 * τ * r) (-2 * τ) s).exp
  have hibp := AbsolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt
    hexp_ac hW_sq_ac (Filter.Eventually.of_forall fun s _ ↦ hexp_deriv s) hW_sq_deriv
  have hW0 : W 0 = wRep0 w := by simp [W, wRep0_apply]
  have hW1 : W 1 = wRep1 w := by simp [W, wRep1_apply]
  have hae := TauCeti.W1p.value_ae_eq_intervalRepresentativeL zero_lt_one w
  have hLHS : (∫ s in (0 : ℝ)..1, Real.exp (-2 * τ * s) * (2 * W s * TauCeti.W1p.gradient w s)) =
      2 * ∫ s in Ioo (0 : ℝ) 1,
        Real.exp (-2 * τ * s) * TauCeti.W1p.value w s * TauCeti.W1p.gradient w s := by
    rw [show (∫ s in (0 : ℝ)..1, Real.exp (-2 * τ * s) * (2 * W s * TauCeti.W1p.gradient w s)) =
        2 * ∫ s in (0 : ℝ)..1, Real.exp (-2 * τ * s) * W s * TauCeti.W1p.gradient w s by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun _ _ ↦ by ring,
      intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    exact congrArg (2 * ·) (integral_congr_ae (hae.mono fun s hs ↦ by dsimp only [W]; rw [hs]))
  have hRHS : (∫ s in (0 : ℝ)..1, -2 * τ * Real.exp (-2 * τ * s) * (W s) ^ 2) =
      -2 * τ * ∫ s in Ioo (0 : ℝ) 1, Real.exp (-2 * τ * s) * (TauCeti.W1p.value w s) ^ 2 := by
    simp_rw [mul_assoc (-2 * τ)]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo]
    exact congrArg (-2 * τ * ·) (integral_congr_ae (hae.mono fun s hs ↦ by
      dsimp only [W]; rw [hs]))
  rw [hLHS, hRHS, hW0, hW1] at hibp
  simp only [mul_one, mul_zero, Real.exp_zero, one_mul] at hibp; linarith

private lemma integrable_value_sq (w : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2) :
    Integrable (fun s ↦ (TauCeti.W1p.value w s) ^ 2) (volume.restrict (Ioo (0 : ℝ) 1)) := by
  simpa [Real.norm_eq_abs, sq_abs] using (Lp.memLp (TauCeti.W1p.value w)).norm.integrable_sq

private lemma integrable_exp_mul_value_sq {τ : ℝ} (hτ : 0 < τ)
    (w : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2) :
    Integrable (fun s ↦ Real.exp (-2 * τ * s) * (TauCeti.W1p.value w s) ^ 2)
      (volume.restrict (Ioo (0 : ℝ) 1)) := by
  have hsq := integrable_value_sq w
  have hexp : Continuous (fun s : ℝ ↦ Real.exp (-2 * τ * s)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  refine Integrable.mono' hsq (hexp.aestronglyMeasurable.mul hsq.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (sq_nonneg _))]
  exact mul_le_of_le_one_left (sq_nonneg _) (Real.exp_le_one_iff.mpr (by nlinarith [hs.1]))

/-- Lower exponential weight bound on `(0, 1)` for `τ > 0`:
`e^{-2 τ} ∫_0^1 w(s)² ds ≤ ∫_0^1 e^{-2 τ s} w(s)² ds`. -/
theorem exp_mul_integral_value_sq_le_integral_exp_mul_value_sq {τ : ℝ} (hτ : 0 < τ)
    (w : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2) :
    Real.exp (-2 * τ) * (∫ s in Ioo (0 : ℝ) 1, (TauCeti.W1p.value w s) ^ 2) ≤
      ∫ s in Ioo (0 : ℝ) 1, Real.exp (-2 * τ * s) * (TauCeti.W1p.value w s) ^ 2 := by
  rw [← MeasureTheory.integral_const_mul]
  refine integral_mono_ae ((integrable_value_sq w).const_mul _)
    (integrable_exp_mul_value_sq hτ w) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith [hs.2])) (sq_nonneg _)

/-- Upper exponential weight bound on `(0, 1)` for `τ > 0`:
`∫_0^1 e^{-2 τ s} w(s)² ds ≤ ∫_0^1 w(s)² ds`. -/
theorem integral_exp_mul_value_sq_le_integral_value_sq {τ : ℝ} (hτ : 0 < τ)
    (w : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2) :
    (∫ s in Ioo (0 : ℝ) 1, Real.exp (-2 * τ * s) * (TauCeti.W1p.value w s) ^ 2) ≤
      ∫ s in Ioo (0 : ℝ) 1, (TauCeti.W1p.value w s) ^ 2 := by
  refine integral_mono_ae (integrable_exp_mul_value_sq hτ w) (integrable_value_sq w) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  exact mul_le_of_le_one_left (sq_nonneg _) (Real.exp_le_one_iff.mpr (by nlinarith [hs.1]))

/-- Exponentially weighted `L²(0, 1)` norm bound for `τ > 0`:
`∫_0^1 e^{-2 τ s} w(s)² ds ≤ ‖W1p.value w‖²`. -/
theorem integral_exp_mul_value_sq_le_norm_sq {τ : ℝ} (hτ : 0 < τ)
    (w : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2) :
    (∫ s in Ioo (0 : ℝ) 1, Real.exp (-2 * τ * s) * (TauCeti.W1p.value w s) ^ 2) ≤
      ‖TauCeti.W1p.value w‖ ^ 2 :=
  (integral_exp_mul_value_sq_le_integral_value_sq hτ w).trans_eq
    (TauCeti.W1p.integral_value_sq_eq_norm_value_sq w)

/-- Duhamel solution profile `s ↦ w₀ e^{-τ s} + τ ∫_0^s e^{(r - s) τ} h(r) dr` for `w + τ⁻¹ w' = h`
on `[0, 1]` with left boundary datum `w(0) = w₀`. -/
def transportResolventFun (τ w₀ : ℝ) (h : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) (s : ℝ) : ℝ :=
  w₀ * Real.exp (-τ * s) + τ * ∫ r in (0 : ℝ)..s, Real.exp ((r - s) * τ) * h r
/-- Definitional formula for `transportResolventFun`. -/
theorem transportResolventFun_def (τ w₀ : ℝ) (h : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    transportResolventFun τ w₀ h =
      fun s ↦ w₀ * Real.exp (-τ * s) + τ * ∫ r in (0 : ℝ)..s, Real.exp ((r - s) * τ) * h r := by
  rfl
/-- Pointwise evaluation formula for `transportResolventFun`. -/
@[grind =] theorem transportResolventFun_apply (τ w₀ : ℝ)
    (h : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) (s : ℝ) :
    transportResolventFun τ w₀ h s =
      w₀ * Real.exp (-τ * s) + τ * ∫ r in (0 : ℝ)..s, Real.exp ((r - s) * τ) * h r := by rfl
/-- Left endpoint evaluation `transportResolventFun τ w₀ h 0 = w₀`. -/
@[simp] theorem transportResolventFun_zero (τ w₀ : ℝ)
    (h : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    transportResolventFun τ w₀ h 0 = w₀ := by simp [transportResolventFun_apply]

private lemma intervalIntegrable_exp_mul_lp (τ : ℝ)
    (h : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    IntervalIntegrable (fun r ↦ Real.exp (r * τ) * h r) volume 0 1 := by
  have hh : IntegrableOn (h : ℝ → ℝ) (Ioo (0 : ℝ) 1) volume := (Lp.memLp h).integrable (by norm_num)
  have hexp : Continuous (fun r : ℝ ↦ Real.exp (r * τ)) :=
    Real.continuous_exp.comp (continuous_id.mul continuous_const)
  have hint : IntegrableOn (fun r ↦ Real.exp (r * τ) * h r) (Ioo (0 : ℝ) 1) volume := by
    refine Integrable.mono' (hh.norm.const_mul (max (Real.exp 0) (Real.exp τ)))
      (hexp.aestronglyMeasurable.mul hh.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _)]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rcases le_or_gt 0 τ with hτ0 | hτ0
    · exact (Real.exp_le_exp.mpr (by nlinarith [hr.2])).trans (le_max_right _ _)
    · exact (Real.exp_le_exp.mpr (by nlinarith [hr.1])).trans (le_max_left _ _)
  exact hint.intervalIntegrable_of_mem_Icc
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)

private lemma transportResolventFun_eq_factored (τ w₀ : ℝ)
    (h : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) (s : ℝ) :
    transportResolventFun τ w₀ h s =
      Real.exp (-τ * s) * (w₀ + τ * ∫ r in (0 : ℝ)..s, Real.exp (r * τ) * h r) := by
  rw [transportResolventFun_apply, show (∫ r in (0 : ℝ)..s, Real.exp ((r - s) * τ) * h r) =
      Real.exp (-τ * s) * ∫ r in (0 : ℝ)..s, Real.exp (r * τ) * h r by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun r _ ↦ by
      rw [← mul_assoc, ← Real.exp_add]; exact congrArg (fun z ↦ Real.exp z * h r) (by ring)]
  ring

private lemma exists_transportResolvent (τ w₀ : ℝ)
    (h : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    ∃ w : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2,
      (∀ t : Icc (0 : ℝ) 1,
        TauCeti.W1p.intervalRepresentativeL zero_lt_one w t = transportResolventFun τ w₀ h t.1) ∧
      TauCeti.W1p.value w =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] transportResolventFun τ w₀ h ∧
      TauCeti.W1p.gradient w =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
        fun s ↦ τ * (h s - transportResolventFun τ w₀ h s) := by
  have hint := intervalIntegrable_exp_mul_lp τ h
  have hac : AbsolutelyContinuousOnInterval (transportResolventFun τ w₀ h) 0 1 := by
    have hlin : AbsolutelyContinuousOnInterval
        (fun s ↦ w₀ + τ * ∫ r in (0 : ℝ)..s, Real.exp (r * τ) * h r) 0 1 :=
      contDiff_const.contDiffOn.absolutelyContinuousOnInterval.add
        ((hint.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc).const_smul τ)
    have hexp : AbsolutelyContinuousOnInterval (fun s : ℝ ↦ Real.exp (-τ * s)) 0 1 :=
      ((contDiff_const.mul contDiff_id).exp).contDiffOn.absolutelyContinuousOnInterval
    exact ((AbsolutelyContinuousOnInterval.prodMk hexp hlin).comp_of_contDiffAt
      (φ := fun p : ℝ × ℝ ↦ p.1 * p.2)
      (fun _ _ ↦ (contDiff_mul (n := 1)).contDiffAt)).congr fun s _ ↦
        (transportResolventFun_eq_factored τ w₀ h s).symm
  have hae_deriv : ∀ᵐ s, s ∈ Ioo (0 : ℝ) 1 →
      HasDerivAt (transportResolventFun τ w₀ h)
        (τ * (h s - transportResolventFun τ w₀ h s)) s := by
    filter_upwards [hint.ae_hasDerivAt_integral] with s hs hmem
    have hprim := hs (Icc_subset_uIcc (Ioo_subset_Icc_self hmem)) 0 left_mem_uIcc
    have hlin : HasDerivAt (fun t ↦ w₀ + τ * ∫ r in (0 : ℝ)..t, Real.exp (r * τ) * h r)
        (τ * (Real.exp (s * τ) * h s)) s := by simpa using (hprim.const_mul τ).const_add w₀
    have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-τ * t)) (-τ * Real.exp (-τ * s)) s := by
      simpa only [mul_comm] using (by simpa using (hasDerivAt_id s).const_mul (-τ) :
        HasDerivAt (fun t : ℝ ↦ -τ * t) (-τ) s).exp
    rw [funext (transportResolventFun_eq_factored τ w₀ h)]
    refine (hexp.mul hlin).congr_deriv ?_
    have hexp_cancel : Real.exp (-τ * s) * Real.exp (s * τ) = 1 := by
      rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    calc
      -τ * Real.exp (-τ * s) * (w₀ + τ * ∫ r in (0 : ℝ)..s, Real.exp (r * τ) * h r) +
          Real.exp (-τ * s) * (τ * (Real.exp (s * τ) * h s))
        = -τ * (Real.exp (-τ * s) * (w₀ + τ * ∫ r in (0 : ℝ)..s, Real.exp (r * τ) * h r)) +
            τ * ((Real.exp (-τ * s) * Real.exp (s * τ)) * h s) := by ring
      _ = τ * (h s - Real.exp (-τ * s) * (w₀ + τ * ∫ r in (0 : ℝ)..s, Real.exp (r * τ) * h r)) := by
          rw [hexp_cancel, one_mul]; ring
  have hf_mem : MemLp (transportResolventFun τ w₀ h) 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
    hac.continuousOn.memLp_restrict_of_subset_isCompact isCompact_uIcc measurableSet_Ioo
      (Ioo_subset_Icc_self.trans Icc_subset_uIcc) 2
  have hmem : MemLp (deriv (transportResolventFun τ w₀ h)) 2 (volume.restrict (Ioo (0 : ℝ) 1)) := by
    refine (((Lp.memLp h).sub hf_mem).const_mul τ).ae_eq ?_
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
    exact hae_deriv.mono fun s hs hm ↦ (hs hm).deriv.symm
  obtain ⟨w, hval, hgrad⟩ := hac.exists_w1p_value_gradient_ae_eq hmem
  have hcont_Icc : ContinuousOn (transportResolventFun τ w₀ h) (Icc (0 : ℝ) 1) := by
    simpa [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using hac.continuousOn
  let wCont : C(Icc (0 : ℝ) 1, ℝ) := ⟨fun t ↦ transportResolventFun τ w₀ h t.1,
    hcont_Icc.domRestrict⟩
  have hrep : TauCeti.W1p.intervalRepresentativeL zero_lt_one w = wCont := by
    apply (TauCeti.W1p.intervalRepresentativeL_eq_iff zero_lt_one w wCont).2
    filter_upwards [hval, ae_restrict_mem measurableSet_Ioo] with s hs hm
    rwa [projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hm)]
  refine ⟨w, fun t ↦ congrArg (fun g : C(Icc (0 : ℝ) 1, ℝ) ↦ g t) hrep, hval, hgrad.trans ?_⟩
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
  exact hae_deriv.mono fun s hs hm ↦ (hs hm).deriv

/-- Canonical `H¹(0, 1)` solution `w` of the transport resolvent ODE `w + τ⁻¹ w' = h` with left
boundary condition `w(0) = w₀`. -/
def transportResolvent {τ : ℝ} (_hτ : 0 < τ) (w₀ : ℝ)
    (h : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 :=
  (exists_transportResolvent τ w₀ h).choose
/-- Pointwise evaluation of the continuous representative of `transportResolvent` on `[0, 1]`. -/
theorem intervalRepresentativeL_transportResolvent {τ : ℝ} (hτ : 0 < τ) (w₀ : ℝ)
    (h : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) (t : Icc (0 : ℝ) 1) :
    TauCeti.W1p.intervalRepresentativeL zero_lt_one (transportResolvent hτ w₀ h) t =
      transportResolventFun τ w₀ h t.1 :=
  (exists_transportResolvent τ w₀ h).choose_spec.1 t
/-- Almost-everywhere value formula for `transportResolvent`. -/
theorem value_transportResolvent_ae {τ : ℝ} (hτ : 0 < τ) (w₀ : ℝ)
    (h : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    TauCeti.W1p.value (transportResolvent hτ w₀ h) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      transportResolventFun τ w₀ h :=
  (exists_transportResolvent τ w₀ h).choose_spec.2.1
/-- Almost-everywhere gradient formula for `transportResolvent`. -/
theorem gradient_transportResolvent_ae {τ : ℝ} (hτ : 0 < τ) (w₀ : ℝ)
    (h : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    TauCeti.W1p.gradient (transportResolvent hτ w₀ h) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun s ↦ τ * (h s - transportResolventFun τ w₀ h s) :=
  (exists_transportResolvent τ w₀ h).choose_spec.2.2
/-- Left endpoint trace of `transportResolvent`: `w(0) = w₀`. -/
@[simp] theorem wRep0_transportResolvent {τ : ℝ} (hτ : 0 < τ) (w₀ : ℝ)
    (h : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    wRep0 (transportResolvent hτ w₀ h) = w₀ := by
  rw [wRep0_apply, intervalRepresentativeL_transportResolvent, transportResolventFun_zero]
/-- Right endpoint trace of `transportResolvent`:
`w(1) = w₀ e^{-τ} + τ ∫_{(0, 1)} e^{(r - 1) τ} h(r) dr`. -/
theorem wRep1_transportResolvent {τ : ℝ} (hτ : 0 < τ) (w₀ : ℝ)
    (h : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    wRep1 (transportResolvent hτ w₀ h) =
      w₀ * Real.exp (-τ) + τ * ∫ r in Ioo (0 : ℝ) 1, Real.exp ((r - 1) * τ) * h r := by
  rw [wRep1_apply, intervalRepresentativeL_transportResolvent, transportResolventFun_apply]
  simp only [mul_one, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
/-- The Duhamel class `transportResolvent hτ w₀ h` solves `w + τ⁻¹ • w' = h` in `L²(0, 1)`. -/
@[simp] theorem value_add_inv_smul_gradient_transportResolvent {τ : ℝ} (hτ : 0 < τ) (w₀ : ℝ)
    (h : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    TauCeti.W1p.value (transportResolvent hτ w₀ h) +
      τ⁻¹ • TauCeti.W1p.gradient (transportResolvent hτ w₀ h) = h := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_add (TauCeti.W1p.value (transportResolvent hτ w₀ h))
      (τ⁻¹ • TauCeti.W1p.gradient (transportResolvent hτ w₀ h)),
    Lp.coeFn_smul τ⁻¹ (TauCeti.W1p.gradient (transportResolvent hτ w₀ h)),
    value_transportResolvent_ae hτ w₀ h,
    gradient_transportResolvent_ae hτ w₀ h] with s hadd hsmul hval hgrad
  rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul, hval, hgrad,
    inv_mul_cancel_left₀ hτ.ne']; ring

/-- Uniqueness for the transport resolvent ODE: any `w ∈ H¹(0, 1)` solving `w + τ⁻¹ • w' = h` with
`wRep0 w = w₀` equals `transportResolvent hτ w₀ h`. -/
theorem eq_transportResolvent_of_ode {τ : ℝ} (hτ : 0 < τ) {w₀ : ℝ}
    {h : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))}
    {w : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2}
    (hode : TauCeti.W1p.value w + τ⁻¹ • TauCeti.W1p.gradient w = h) (hw0 : wRep0 w = w₀) :
    w = transportResolvent hτ w₀ h := by
  set d := w - transportResolvent hτ w₀ h
  have hd0 : wRep0 d = 0 := by rw [show d = w - transportResolvent hτ w₀ h from rfl,
    wRep0_sub, hw0, wRep0_transportResolvent, sub_self]
  have hd_ode : TauCeti.W1p.value d + τ⁻¹ • TauCeti.W1p.gradient d = 0 := by
    calc
      TauCeti.W1p.value d + τ⁻¹ • TauCeti.W1p.gradient d
        = (TauCeti.W1p.value w + τ⁻¹ • TauCeti.W1p.gradient w) -
            (TauCeti.W1p.value (transportResolvent hτ w₀ h) +
              τ⁻¹ • TauCeti.W1p.gradient (transportResolvent hτ w₀ h)) := by
          simp only [d, ← TauCeti.W1p.valueL_apply, ← TauCeti.W1p.gradientL_apply, map_sub,
            smul_sub]; abel
      _ = 0 := by rw [hode, value_add_inv_smul_gradient_transportResolvent, sub_self]
  have hd_ae : ∀ᵐ s ∂volume.restrict (Ioo (0 : ℝ) 1),
      TauCeti.W1p.value d s + τ⁻¹ * TauCeti.W1p.gradient d s = 0 := by
    have hzero : (TauCeti.W1p.value d + τ⁻¹ • TauCeti.W1p.gradient d :
        Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] 0 :=
      hd_ode ▸ Lp.coeFn_zero ℝ 2 _
    filter_upwards [Lp.coeFn_add (TauCeti.W1p.value d) (τ⁻¹ • TauCeti.W1p.gradient d),
      Lp.coeFn_smul τ⁻¹ (TauCeti.W1p.gradient d), hzero] with s hadd hsmul hz
    rwa [hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul] at hz
  have hprod_zero :
      (∫ s in Ioo (0 : ℝ) 1, TauCeti.W1p.value d s * TauCeti.W1p.gradient d s) =
        -τ * ∫ s in Ioo (0 : ℝ) 1, (TauCeti.W1p.value d s) ^ 2 := by
    rw [← MeasureTheory.integral_const_mul]
    refine integral_congr_ae (hd_ae.mono fun s hs ↦ ?_)
    dsimp only
    have h1 : τ * (TauCeti.W1p.value d s + τ⁻¹ * TauCeti.W1p.gradient d s) = 0 := by
      rw [hs, mul_zero]
    have hgrad_eq : TauCeti.W1p.gradient d s = -τ * TauCeti.W1p.value d s := by
      linarith [mul_inv_cancel_left₀ hτ.ne' (TauCeti.W1p.gradient d s)]
    rw [hgrad_eq]; ring
  have hibp := integral_transport_mul_gradient d
  have hnorm : (∫ s in Ioo (0 : ℝ) 1, (TauCeti.W1p.value d s) ^ 2) = ‖TauCeti.W1p.value d‖ ^ 2 :=
    TauCeti.W1p.integral_value_sq_eq_norm_value_sq d
  rw [hd0, hprod_zero, hnorm] at hibp
  have hv0 : ‖TauCeti.W1p.value d‖ = 0 :=
    sq_eq_zero_iff.mp (le_antisymm (by nlinarith [sq_nonneg (wRep1 d)]) (sq_nonneg _))
  refine sub_eq_zero.mp (TauCeti.W1p.ext_value ?_)
  rw [← TauCeti.W1p.valueL_apply 0, map_zero]; exact norm_eq_zero.mp hv0

/-- **Second-order one-dimensional du Bois-Reymond lemma on `(0, 1)`.**
If `f` is locally integrable on `(0, 1)` and `∫_{(0, 1)} f(x) φ''(x) dx = 0` for every smooth
compactly supported test function `φ ∈ 𝓓((0, 1), ℝ)`, then `f` agrees almost everywhere on `(0, 1)`
with an affine function `x ↦ c₀ + c₁ x`. -/
theorem exists_ae_eq_affine_Ioo_of_integral_deriv_deriv_mul_eq_zero {f : ℝ → ℝ}
    (hf : LocallyIntegrableOn f (Ioo (0 : ℝ) 1))
    (h : ∀ φ : 𝓓(⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩, ℝ),
      ∫ x in Ioo (0 : ℝ) 1, f x * deriv (deriv (φ : ℝ → ℝ)) x = 0) :
    ∃ c₀ c₁ : ℝ, f =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] fun x ↦ c₀ + c₁ * x := by
  let β : ContDiffBump ((1 : ℝ) / 2) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩
  set ρ : ℝ → ℝ := β.normed volume with hρ_def
  have hρ_cd : ContDiff ℝ ∞ ρ := β.contDiff_normed
  have hρ_ts : tsupport ρ ⊆ Ioo (0 : ℝ) 1 := by
    rw [hρ_def, β.tsupport_normed_eq, show β.rOut = 1 / 4 from rfl, Real.closedBall_eq_Icc]
    exact Icc_subset_Ioo (by norm_num) (by norm_num)
  have hρ_int : Integrable ρ :=
    hρ_cd.continuous.integrable_of_hasCompactSupport β.hasCompactSupport_normed
  let dρ : ℝ → ℝ := deriv ρ
  have hdρ_ts : tsupport dρ ⊆ Ioo (0 : ℝ) 1 := (tsupport_deriv_subset (f := ρ)).trans hρ_ts
  let dρTest : 𝓓(⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩, ℝ) :=
    ⟨dρ, hρ_cd.deriv',
      isCompact_Icc.of_isClosed_subset (isClosed_tsupport dρ) (hdρ_ts.trans Ioo_subset_Icc_self),
      hdρ_ts⟩
  have hdρ_f_int : Integrable (fun x ↦ dρ x * f x) :=
    (TestFunction.integrable_smul dρTest hf).congr (Eventually.of_forall fun _ ↦ rfl)
  set c₁ : ℝ := -∫ x, dρ x * f x
  have h_pair : ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → tsupport ψ ⊆ Ioo (0 : ℝ) 1 →
      ∫ x, deriv ψ x • (f x - c₁ * x) = 0 := by
    intro ψ hψ hψs
    have hψ_int : Integrable ψ := hψ.continuous.integrable_of_hasCompactSupport
      (isCompact_Icc.of_isClosed_subset (isClosed_tsupport ψ) (hψs.trans Ioo_subset_Icc_self))
    set a := ∫ y, ψ y
    set g : ℝ → ℝ := fun x ↦ ψ x - a * ρ x
    have hg_cd : ContDiff ℝ ∞ g := hψ.sub (contDiff_const.mul hρ_cd)
    have hg_ts : tsupport g ⊆ Ioo (0 : ℝ) 1 :=
      (tsupport_sub _ _).trans (union_subset hψs (tsupport_mul_subset_right.trans hρ_ts))
    have hg_int : ∫ x, g x = 0 := by
      simp only [g]
      rw [integral_sub hψ_int (hρ_int.const_mul a), MeasureTheory.integral_const_mul,
        β.integral_normed, mul_one, sub_self]
    obtain ⟨φ₀, hφ₀_cd, hφ₀_ts, hφ₀_deriv⟩ :=
      hg_cd.exists_contDiff_deriv_eq_of_integral_eq_zero hg_ts hg_int
    let φTest : 𝓓(⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩, ℝ) :=
      ⟨φ₀, hφ₀_cd,
        isCompact_Icc.of_isClosed_subset (isClosed_tsupport φ₀) (hφ₀_ts.trans Ioo_subset_Icc_self),
        hφ₀_ts⟩
    have hφTest_zero := h φTest
    have hderiv2 : deriv (deriv (φTest : ℝ → ℝ)) = fun x ↦ deriv ψ x - a * dρ x := by
      change deriv (deriv φ₀) = _; rw [hφ₀_deriv]; ext x
      exact (((hψ.differentiable (by simp) x).hasDerivAt).sub
        (((hρ_cd.differentiable (by simp) x).hasDerivAt).const_mul a)).deriv
    have hdψ_ts : tsupport (deriv ψ) ⊆ Ioo (0 : ℝ) 1 :=
      (tsupport_deriv_subset (f := ψ)).trans hψs
    let dψTest : 𝓓(⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩, ℝ) :=
      ⟨deriv ψ, hψ.deriv',
        isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (hdψ_ts.trans Ioo_subset_Icc_self),
        hdψ_ts⟩
    have hdψ_f_int : Integrable (fun x ↦ deriv ψ x * f x) :=
      (TestFunction.integrable_smul dψTest hf).congr (Eventually.of_forall fun _ ↦ rfl)
    have hcompl : ∀ x ∉ Ioo (0 : ℝ) 1, f x * deriv (deriv (φTest : ℝ → ℝ)) x = 0 := fun x hx ↦ by
      have hts2 := (tsupport_deriv_subset (f := deriv (φTest : ℝ → ℝ))).trans
        ((tsupport_deriv_subset (f := (φTest : ℝ → ℝ))).trans hφ₀_ts)
      rw [image_eq_zero_of_notMem_tsupport (fun hts ↦ hx (hts2 hts)), mul_zero]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hcompl,
      show (fun x ↦ f x * deriv (deriv (φTest : ℝ → ℝ)) x) =
        fun x ↦ deriv ψ x * f x - a * (dρ x * f x) by ext x; rw [hderiv2]; ring,
      integral_sub hdψ_f_int (hdρ_f_int.const_mul a), MeasureTheory.integral_const_mul]
      at hφTest_zero
    have h_f_term : ∫ x, deriv ψ x * f x = -c₁ * a := by linarith
    have hψ0 : ∀ x ∉ Ioo (0 : ℝ) 1, ψ x = 0 := fun _ hx ↦
      image_eq_zero_of_notMem_tsupport fun hts ↦ hx (hψs hts)
    have hdψ0 : ∀ x ∉ Ioo (0 : ℝ) 1, deriv ψ x = 0 := fun _ hx ↦
      image_eq_zero_of_notMem_tsupport fun hts ↦ hx (hdψ_ts hts)
    have hlin_ac : AbsolutelyContinuousOnInterval (fun x : ℝ ↦ c₁ * x) 0 1 :=
      (contDiff_const.mul contDiff_id).contDiffOn.absolutelyContinuousOnInterval
    have hψ_ac : AbsolutelyContinuousOnInterval ψ 0 1 :=
      (hψ.of_le (by simp)).contDiffOn.absolutelyContinuousOnInterval
    have hibp := AbsolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt
      hlin_ac hψ_ac (Filter.Eventually.of_forall fun x _ ↦ by
        simpa using (hasDerivAt_id' x).const_mul c₁)
      (Filter.Eventually.of_forall fun x _ ↦ (hψ.differentiable (by simp) x).hasDerivAt)
    have h_x_term : ∫ x, deriv ψ x * (c₁ * x) = -c₁ * a := by
      have h1 : ∫ x, deriv ψ x * (c₁ * x) = ∫ x in (0 : ℝ)..1, (c₁ * x) * deriv ψ x := by
        rw [← intervalIntegral.integral_congr fun _ _ ↦ mul_comm _ _,
          intervalIntegral.integral_of_le zero_le_one]
        exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
          rw [hdψ0 x (fun hm ↦ hx ⟨hm.1, hm.2.le⟩), zero_mul]).symm
      have ha_eq : ∫ x in (0 : ℝ)..1, c₁ * ψ x = c₁ * a := by
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le zero_le_one]
        exact congrArg (c₁ * ·) (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦
          hψ0 x fun hm ↦ hx ⟨hm.1, hm.2.le⟩)
      rw [h1, hibp, hψ0 1 (by simp), hψ0 0 (by simp), ha_eq]; ring
    have hdψ_x_int : Integrable (fun x ↦ deriv ψ x * (c₁ * x)) :=
      (TestFunction.integrable_smul dψTest
        ((continuous_const.mul continuous_id).continuousOn.locallyIntegrableOn
          measurableSet_Ioo)).congr (Eventually.of_forall fun _ ↦ rfl)
    rw [show (fun x ↦ deriv ψ x • (f x - c₁ * x)) =
        fun x ↦ deriv ψ x * f x - deriv ψ x * (c₁ * x) by ext x; simp [smul_eq_mul, mul_sub],
      integral_sub hdψ_f_int hdψ_x_int, h_f_term, h_x_term, sub_self]
  have hf_sub_loc : LocallyIntegrableOn (fun x ↦ f x - c₁ * x) (Ioo (0 : ℝ) 1) :=
    hf.sub ((continuous_const.mul continuous_id).continuousOn.locallyIntegrableOn measurableSet_Ioo)
  obtain ⟨c₀, hc₀⟩ := hf_sub_loc.exists_ae_eq_const_Ioo_of_integral_deriv_smul_eq_zero h_pair
  exact ⟨c₀, c₁, hc₀.mono fun _ hx ↦ by linarith⟩

/-- Hermite cubic polynomial `x² (3 - 2 x)` vanishing to first order at `0` with value `1` and
slope `0` at `1`. -/
def hermiteRightVal (x : ℝ) : ℝ := x ^ 2 * (3 - 2 * x)
/-- Definitional formula for `hermiteRightVal`. -/
theorem hermiteRightVal_def : hermiteRightVal = fun x ↦ x ^ 2 * (3 - 2 * x) := by rfl
/-- Pointwise evaluation formula for `hermiteRightVal`. -/
@[grind =] theorem hermiteRightVal_apply (x : ℝ) :
    hermiteRightVal x = x ^ 2 * (3 - 2 * x) := by rfl
/-- `hermiteRightVal` is smooth (`C^∞`) on `ℝ`. -/
theorem contDiff_hermiteRightVal : ContDiff ℝ ∞ hermiteRightVal := by
  rw [hermiteRightVal_def]
  exact (contDiff_id.pow 2).mul (contDiff_const.sub (contDiff_const.mul contDiff_id))
/-- Classical derivative of `hermiteRightVal`: `deriv hermiteRightVal x = 6 x (1 - x)`. -/
theorem deriv_hermiteRightVal (x : ℝ) : deriv hermiteRightVal x = 6 * x * (1 - x) := by
  have hd : HasDerivAt hermiteRightVal ((2 * x ^ (2 - 1)) * (3 - 2 * x) + x ^ 2 * (-2)) x := by
    rw [hermiteRightVal_def]
    exact (by simpa using hasDerivAt_pow 2 x : HasDerivAt (fun t : ℝ ↦ t ^ 2) _ x).mul
      (by simpa using ((hasDerivAt_id' x).const_mul 2).const_sub 3)
  rw [hd.deriv]; ring
/-- Left endpoint value `hermiteRightVal 0 = 0`. -/
@[simp] theorem hermiteRightVal_zero : hermiteRightVal 0 = 0 := by simp [hermiteRightVal_apply]
/-- Left endpoint slope `deriv hermiteRightVal 0 = 0`. -/
@[simp] theorem deriv_hermiteRightVal_zero : deriv hermiteRightVal 0 = 0 := by
  simp [deriv_hermiteRightVal]
/-- Right endpoint value `hermiteRightVal 1 = 1`. -/
@[simp] theorem hermiteRightVal_one : hermiteRightVal 1 = 1 := by
  rw [hermiteRightVal_apply]; norm_num
/-- Right endpoint slope `deriv hermiteRightVal 1 = 0`. -/
@[simp] theorem deriv_hermiteRightVal_one : deriv hermiteRightVal 1 = 0 := by
  simp [deriv_hermiteRightVal]

/-- Hermite cubic polynomial `x² (x - 1)` vanishing to first order at `0` with value `0` and
slope `1` at `1`. -/
def hermiteRightSlope (x : ℝ) : ℝ := x ^ 2 * (x - 1)
/-- Definitional formula for `hermiteRightSlope`. -/
theorem hermiteRightSlope_def : hermiteRightSlope = fun x ↦ x ^ 2 * (x - 1) := by rfl
/-- Pointwise evaluation formula for `hermiteRightSlope`. -/
@[grind =] theorem hermiteRightSlope_apply (x : ℝ) :
    hermiteRightSlope x = x ^ 2 * (x - 1) := by rfl
/-- `hermiteRightSlope` is smooth (`C^∞`) on `ℝ`. -/
theorem contDiff_hermiteRightSlope : ContDiff ℝ ∞ hermiteRightSlope := by
  rw [hermiteRightSlope_def]
  exact (contDiff_id.pow 2).mul (contDiff_id.sub contDiff_const)
/-- Classical derivative of `hermiteRightSlope`: `deriv hermiteRightSlope x = x (3 x - 2)`. -/
theorem deriv_hermiteRightSlope (x : ℝ) : deriv hermiteRightSlope x = x * (3 * x - 2) := by
  have hd : HasDerivAt hermiteRightSlope ((2 * x ^ (2 - 1)) * (x - 1) + x ^ 2 * 1) x := by
    rw [hermiteRightSlope_def]
    exact (by simpa using hasDerivAt_pow 2 x : HasDerivAt (fun t : ℝ ↦ t ^ 2) _ x).mul
      ((hasDerivAt_id' x).sub_const 1)
  rw [hd.deriv]; ring
/-- Left endpoint value `hermiteRightSlope 0 = 0`. -/
@[simp] theorem hermiteRightSlope_zero : hermiteRightSlope 0 = 0 := by
  simp [hermiteRightSlope_apply]
/-- Left endpoint slope `deriv hermiteRightSlope 0 = 0`. -/
@[simp] theorem deriv_hermiteRightSlope_zero : deriv hermiteRightSlope 0 = 0 := by
  simp [deriv_hermiteRightSlope]
/-- Right endpoint value `hermiteRightSlope 1 = 0`. -/
@[simp] theorem hermiteRightSlope_one : hermiteRightSlope 1 = 0 := by
  simp [hermiteRightSlope_apply]
/-- Right endpoint slope `deriv hermiteRightSlope 1 = 1`. -/
@[simp] theorem deriv_hermiteRightSlope_one : deriv hermiteRightSlope 1 = 1 := by
  rw [deriv_hermiteRightSlope]; norm_num

/-- Boundary coefficient identification via the two Hermite cubics `hermiteRightVal` and
`hermiteRightSlope`: if `A * φ 1 + B * deriv φ 1 = 0` holds for both `φ = hermiteRightVal` and
`φ = hermiteRightSlope`, then `A = 0 ∧ B = 0`. -/
theorem eq_zero_of_hermiteRight_boundary_eq_zero {A B : ℝ}
    (hval : A * hermiteRightVal 1 + B * deriv hermiteRightVal 1 = 0)
    (hslope : A * hermiteRightSlope 1 + B * deriv hermiteRightSlope 1 = 0) :
    A = 0 ∧ B = 0 := by
  simp only [hermiteRightVal_one, deriv_hermiteRightVal_one, hermiteRightSlope_one,
    deriv_hermiteRightSlope_one, mul_one, mul_zero, add_zero, zero_add] at hval hslope
  exact ⟨hval, hslope⟩

end Papers.arxiv_2512_18179
end
