module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yan Dolinsky, "Exponential hedging for the
   Ornstein–Uhlenbeck process in the presence of linear price impact", arXiv:2509.25472,
   https://arxiv.org/abs/2509.25472, DOI: https://doi.org/10.1017/jpr.2026.10124. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Boundary-Value Hyperbolic Variational Problem

This module formalizes in Lean with standard axioms the boundary-value hyperbolic variational
problem on absolutely continuous trajectories with $L^2$ weak derivatives on $[s, T]$
(Lemma 3.1 of `arXiv:2509.25472`).

## Main declarations

* `Papers.«arxiv-2509.25472».IsBoundaryAC`: space $\Gamma^s_{x, y}$ of absolutely continuous
  functions on $[s, T]$ with $L^2$ derivative and boundary values $g(s) = x$, $g(T) = y$.
* `Papers.«arxiv-2509.25472».harmonicAction`, `Papers.«arxiv-2509.25472».harmonicMinimizer`,
  `Papers.«arxiv-2509.25472».harmonicMinValue`: harmonic action functional, unique hyperbolic
  minimizer solving $\ddot{\hat{g}} = \alpha^2 \hat{g}$, quadratic orthogonality decomposition,
  pointwise uniqueness, and closed-form infimum identity.

## Source correspondence

* Section 3, Lemma 3.1 (`\label{lem2}`), lines 497–525 of
  `arxiv.tex`.
-/

public section

namespace Papers.arxiv_2509_25472

open Filter MeasureTheory Set
open scoped Topology

private lemma tanh_half_mul_sinh_local (x : ℝ) :
    Real.tanh (x / 2) * Real.sinh x = Real.cosh x - 1 := by
  have hx : x = 2 * (x / 2) := by ring
  conv_lhs => rw [hx, Real.sinh_two_mul, Real.tanh_eq_sinh_div_cosh]
  conv_rhs => rw [hx, Real.cosh_two_mul, Real.cosh_sq]
  have hc : Real.cosh (x / 2) ≠ 0 := (Real.cosh_pos (x / 2)).ne'
  field_simp [hc]
  ring

private lemma hasDerivAt_mul_sub_right (α T t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ α * (T - u)) (-α) t :=
  (((hasDerivAt_id' t).const_sub T).const_mul α).congr_deriv (by ring)

private lemma hasDerivAt_mul_sub_left (α s t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ α * (u - s)) α t :=
  (((hasDerivAt_id' t).sub_const s).const_mul α).congr_deriv (by ring)

private lemma memLp_two_of_continuousOn_Icc {s T : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc s T)) :
    MemLp f 2 (volume.restrict (Icc s T)) :=
  (memLp_two_iff_integrable_sq (hf.aestronglyMeasurable measurableSet_Icc)).mpr
    (hf.pow 2).integrableOn_Icc

private lemma intervalIntegrable_sq_of_memLp_two {s T : ℝ} (hsT : s ≤ T) {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Icc s T))) :
    IntervalIntegrable (fun t ↦ f t ^ 2) volume s T :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hsT).mpr
    (hf.integrable_sq.mono_measure (Measure.restrict_mono Ioc_subset_Icc_self le_rfl))

private lemma intervalIntegrable_mul_of_memLp_two {s T : ℝ} (hsT : s ≤ T) {f g : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Icc s T)))
    (hg : MemLp g 2 (volume.restrict (Icc s T))) :
    IntervalIntegrable (fun t ↦ f t * g t) volume s T :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hsT).mpr
    ((hf.integrable_mul hg).mono_measure (Measure.restrict_mono Ioc_subset_Icc_self le_rfl))

private lemma ae_eq_zero_Icc_of_integral_sq_eq_zero {s T : ℝ} (hsT : s ≤ T) {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Icc s T))) (hint0 : ∫ t in s..T, f t ^ 2 = 0) :
    f =ᵐ[volume.restrict (Icc s T)] 0 := by
  have hIcc : ∫ t in Icc s T, f t ^ 2 = 0 := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hsT]
    exact hint0
  have hsq0 : (fun t ↦ f t ^ 2) =ᵐ[volume.restrict (Icc s T)] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hf.integrable_sq).mp hIcc
  filter_upwards [hsq0] with t ht using sq_eq_zero_iff.mp ht

private lemma eqOn_zero_Icc_of_continuousOn_of_integral_sq_eq_zero {s T : ℝ} (hsT : s < T)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc s T)) (hint0 : ∫ t in s..T, f t ^ 2 = 0) :
    EqOn f 0 (Icc s T) :=
  MeasureTheory.Measure.eqOn_Icc_of_ae_eq (μ := volume) hsT.ne
    (ae_eq_zero_Icc_of_integral_sq_eq_zero hsT.le (memLp_two_of_continuousOn_Icc hf) hint0)
    hf continuousOn_const

/-- Space $\Gamma^s_{x, y}$ of absolutely continuous functions $g : \mathbb{R} \to \mathbb{R}$ on
$[s, T]$ with square-integrable weak derivative on $[s, T]$ satisfying boundary conditions
$g(s) = x$ and $g(T) = y$. -/
def IsBoundaryAC (s T x y : ℝ) (g : ℝ → ℝ) : Prop :=
  AbsolutelyContinuousOnInterval g s T ∧
    MemLp (deriv g) 2 (volume.restrict (Icc s T)) ∧
    g s = x ∧ g T = y

/-- Unfolding equation for `IsBoundaryAC`. -/
theorem isBoundaryAC_def (s T x y : ℝ) (g : ℝ → ℝ) :
    IsBoundaryAC s T x y g =
      (AbsolutelyContinuousOnInterval g s T ∧
        MemLp (deriv g) 2 (volume.restrict (Icc s T)) ∧
        g s = x ∧ g T = y) := by rfl

/-- Logical characterization of `IsBoundaryAC`. -/
@[simp, grind =]
theorem isBoundaryAC_iff (s T x y : ℝ) (g : ℝ → ℝ) :
    IsBoundaryAC s T x y g ↔
      AbsolutelyContinuousOnInterval g s T ∧
        MemLp (deriv g) 2 (volume.restrict (Icc s T)) ∧
        g s = x ∧ g T = y := by rfl

/-- Quadratic harmonic action functional
$$\frac{1}{2} \int_s^T \dot{g}_t^2\,dt + \frac{1}{2} \alpha^2 \int_s^T g_t^2\,dt.$$ -/
noncomputable def harmonicAction (α s T : ℝ) (g : ℝ → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (∫ t in s..T, (deriv g t) ^ 2) +
    (1 / 2 : ℝ) * α ^ 2 * (∫ t in s..T, (g t) ^ 2)

/-- Unfolding equation for `harmonicAction`. -/
theorem harmonicAction_def (α s T : ℝ) (g : ℝ → ℝ) :
    harmonicAction α s T g =
      (1 / 2 : ℝ) * (∫ t in s..T, (deriv g t) ^ 2) +
        (1 / 2 : ℝ) * α ^ 2 * (∫ t in s..T, (g t) ^ 2) := by rfl

/-- Pointwise evaluation rule for `harmonicAction`. -/
@[simp, grind =]
theorem harmonicAction_apply (α s T : ℝ) (g : ℝ → ℝ) :
    harmonicAction α s T g =
      (1 / 2 : ℝ) * (∫ t in s..T, (deriv g t) ^ 2) +
        (1 / 2 : ℝ) * α ^ 2 * (∫ t in s..T, (g t) ^ 2) := by rfl

/-- Explicit hyperbolic minimizer of the boundary-value harmonic action on $[s, T]$:
$$\hat{g}(t) = \frac{x \sinh(\alpha (T - t)) + y \sinh(\alpha (t - s))}{\sinh(\alpha (T - s))}.$$ -/
noncomputable def harmonicMinimizer (α s T x y t : ℝ) : ℝ :=
  (x * Real.sinh (α * (T - t)) + y * Real.sinh (α * (t - s))) /
    Real.sinh (α * (T - s))

/-- Unfolding equation for `harmonicMinimizer`. -/
theorem harmonicMinimizer_def (α s T x y t : ℝ) :
    harmonicMinimizer α s T x y t =
      (x * Real.sinh (α * (T - t)) + y * Real.sinh (α * (t - s))) /
        Real.sinh (α * (T - s)) := by rfl

/-- Pointwise evaluation rule for `harmonicMinimizer`. -/
@[simp, grind =]
theorem harmonicMinimizer_apply (α s T x y t : ℝ) :
    harmonicMinimizer α s T x y t =
      (x * Real.sinh (α * (T - t)) + y * Real.sinh (α * (t - s))) /
        Real.sinh (α * (T - s)) := by rfl

/-- Closed-form minimum value of the boundary-value harmonic action on $[s, T]$:
$$\frac{1}{2}\alpha\left(\frac{(x - y)^2}{\sinh(\alpha(T - s))}
  + \tanh\!\left(\frac{\alpha(T - s)}{2}\right)(x^2 + y^2)\right).$$ -/
noncomputable def harmonicMinValue (α s T x y : ℝ) : ℝ :=
  (1 / 2 : ℝ) * α *
    ((x - y) ^ 2 / Real.sinh (α * (T - s)) +
      Real.tanh (α * (T - s) / 2) * (x ^ 2 + y ^ 2))

/-- Unfolding equation for `harmonicMinValue`. -/
theorem harmonicMinValue_def (α s T x y : ℝ) :
    harmonicMinValue α s T x y =
      (1 / 2 : ℝ) * α *
        ((x - y) ^ 2 / Real.sinh (α * (T - s)) +
          Real.tanh (α * (T - s) / 2) * (x ^ 2 + y ^ 2)) := by rfl

/-- Pointwise evaluation rule for `harmonicMinValue`. -/
@[simp, grind =]
theorem harmonicMinValue_apply (α s T x y : ℝ) :
    harmonicMinValue α s T x y =
      (1 / 2 : ℝ) * α *
        ((x - y) ^ 2 / Real.sinh (α * (T - s)) +
          Real.tanh (α * (T - s) / 2) * (x ^ 2 + y ^ 2)) := by rfl

/-- Smoothness (`C^∞`) of `harmonicMinimizer α s T x y`. -/
theorem contDiff_harmonicMinimizer (α s T x y : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (harmonicMinimizer α s T x y) := by
  unfold harmonicMinimizer; fun_prop

/-- Left boundary evaluation `harmonicMinimizer α s T x y s = x` when `0 < α` and `s < T`. -/
theorem harmonicMinimizer_left {α s T x y : ℝ} (hα : 0 < α) (hsT : s < T) :
    harmonicMinimizer α s T x y s = x := by
  rw [harmonicMinimizer_def]
  have hs : Real.sinh (α * (T - s)) ≠ 0 :=
    (Real.sinh_pos_iff.mpr (mul_pos hα (sub_pos.mpr hsT))).ne'
  simp [sub_self, Real.sinh_zero, mul_div_cancel_right₀ x hs]

/-- Right boundary evaluation `harmonicMinimizer α s T x y T = y` when `0 < α` and `s < T`. -/
theorem harmonicMinimizer_right {α s T x y : ℝ} (hα : 0 < α) (hsT : s < T) :
    harmonicMinimizer α s T x y T = y := by
  rw [harmonicMinimizer_def]
  have hs : Real.sinh (α * (T - s)) ≠ 0 :=
    (Real.sinh_pos_iff.mpr (mul_pos hα (sub_pos.mpr hsT))).ne'
  simp [sub_self, Real.sinh_zero, mul_div_cancel_right₀ y hs]

/-- Time derivative of `harmonicMinimizer α s T x y` at any `t : ℝ`. -/
theorem hasDerivAt_harmonicMinimizer (α s T x y t : ℝ) :
    HasDerivAt (harmonicMinimizer α s T x y)
      (α * (-x * Real.cosh (α * (T - t)) + y * Real.cosh (α * (t - s))) /
        Real.sinh (α * (T - s))) t := by
  unfold harmonicMinimizer
  have hnum := ((hasDerivAt_mul_sub_right α T t).sinh.const_mul x).add
    ((hasDerivAt_mul_sub_left α s t).sinh.const_mul y)
  exact (hnum.div_const (Real.sinh (α * (T - s)))).congr_deriv (by ring)

/-- Pointwise formula for `deriv (harmonicMinimizer α s T x y) t`. -/
theorem deriv_harmonicMinimizer (α s T x y t : ℝ) :
    deriv (harmonicMinimizer α s T x y) t =
      α * (-x * Real.cosh (α * (T - t)) + y * Real.cosh (α * (t - s))) /
        Real.sinh (α * (T - s)) :=
  (hasDerivAt_harmonicMinimizer α s T x y t).deriv

private lemma contDiff_deriv_harmonicMinimizer (α s T x y : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (deriv (harmonicMinimizer α s T x y)) := by
  have heq : deriv (harmonicMinimizer α s T x y) =
      fun u : ℝ ↦ α * (-x * Real.cosh (α * (T - u)) + y * Real.cosh (α * (u - s))) /
        Real.sinh (α * (T - s)) := by
    ext u; exact deriv_harmonicMinimizer α s T x y u
  rw [heq]; fun_prop

/-- Euler–Lagrange second-derivative ODE $\ddot{\hat{g}}(t) = \alpha^2 \hat{g}(t)$ for
`harmonicMinimizer`. -/
theorem hasDerivAt_deriv_harmonicMinimizer (α s T x y t : ℝ) :
    HasDerivAt (deriv (harmonicMinimizer α s T x y))
      (α ^ 2 * harmonicMinimizer α s T x y t) t := by
  have heq : deriv (harmonicMinimizer α s T x y) =
      fun u : ℝ ↦ α * (-x * Real.cosh (α * (T - u)) + y * Real.cosh (α * (u - s))) /
        Real.sinh (α * (T - s)) := by
    ext u; exact deriv_harmonicMinimizer α s T x y u
  rw [heq, harmonicMinimizer_def]
  have hinner := (((hasDerivAt_mul_sub_right α T t).cosh.const_mul (-x)).add
    ((hasDerivAt_mul_sub_left α s t).cosh.const_mul y)).const_mul α
  exact (hinner.div_const (Real.sinh (α * (T - s)))).congr_deriv (by ring)

/-- The explicit hyperbolic trajectory `harmonicMinimizer α s T x y` belongs to the admissible
boundary-value space `IsBoundaryAC s T x y` for `0 < α` and `s < T`. -/
theorem isBoundaryAC_harmonicMinimizer {α s T x y : ℝ} (hα : 0 < α) (hsT : s < T) :
    IsBoundaryAC s T x y (harmonicMinimizer α s T x y) :=
  ⟨(contDiff_harmonicMinimizer α s T x y (n := 1)).contDiffOn.absolutelyContinuousOnInterval,
    memLp_two_of_continuousOn_Icc
      (contDiff_deriv_harmonicMinimizer α s T x y (n := 0)).continuous.continuousOn,
    harmonicMinimizer_left hα hsT, harmonicMinimizer_right hα hsT⟩

/-- Exact evaluation of `harmonicAction` at `harmonicMinimizer` (`0 < α`, `s < T`). -/
theorem harmonicAction_harmonicMinimizer {α s T x y : ℝ} (hα : 0 < α) (hsT : s < T) :
    harmonicAction α s T (harmonicMinimizer α s T x y) = harmonicMinValue α s T x y := by
  let g₀ := harmonicMinimizer α s T x y
  have hg₀_ac : AbsolutelyContinuousOnInterval g₀ s T :=
    (contDiff_harmonicMinimizer α s T x y (n := 1)).contDiffOn.absolutelyContinuousOnInterval
  have hdg₀_ac : AbsolutelyContinuousOnInterval (deriv g₀) s T :=
    (contDiff_deriv_harmonicMinimizer α s T x y (n := 1)).contDiffOn.absolutelyContinuousOnInterval
  have hibp := hdg₀_ac.integral_mul_deriv_eq_deriv_mul hg₀_ac
  have hdd : ∫ t in s..T, deriv (deriv g₀) t * g₀ t = α ^ 2 * ∫ t in s..T, g₀ t ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [(hasDerivAt_deriv_harmonicMinimizer α s T x y t).deriv]; ring
  rw [harmonicAction_def, harmonicMinValue_def]
  have hsq_int : ∫ t in s..T, (deriv g₀ t) ^ 2 = ∫ t in s..T, deriv g₀ t * deriv g₀ t :=
    intervalIntegral.integral_congr fun t _ ↦ sq (deriv g₀ t)
  change (1 / 2 : ℝ) * (∫ t in s..T, (deriv g₀ t) ^ 2) +
      (1 / 2 : ℝ) * α ^ 2 * (∫ t in s..T, g₀ t ^ 2) = _
  rw [hsq_int, hibp, hdd]
  dsimp only [g₀]
  rw [harmonicMinimizer_left hα hsT, harmonicMinimizer_right hα hsT,
    deriv_harmonicMinimizer, deriv_harmonicMinimizer]
  set u := α * (T - s)
  have hTs : α * (T - T) = 0 := by ring
  have hss : α * (s - s) = 0 := by ring
  rw [hTs, hss, Real.cosh_zero]
  have hth := tanh_half_mul_sinh_local u
  set S := Real.sinh u
  set C := Real.cosh u
  set Th := Real.tanh (u / 2)
  have hs_ne : S ≠ 0 := (Real.sinh_pos_iff.mpr (mul_pos hα (sub_pos.mpr hsT))).ne'
  field_simp [hs_ne]
  linear_combination -(x ^ 2 + y ^ 2) * hth

/-- Exact quadratic orthogonality identity for `harmonicAction`: for any admissible trajectory `g`
satisfying `IsBoundaryAC s T x y g`,
`harmonicAction α s T g = harmonicMinValue α s T x y + harmonicAction α s T (g - ĝ)`. -/
theorem harmonicAction_eq_add_sub {α s T x y : ℝ} (hα : 0 < α) (hsT : s < T) {g : ℝ → ℝ}
    (hg : IsBoundaryAC s T x y g) :
    harmonicAction α s T g =
      harmonicMinValue α s T x y +
        harmonicAction α s T (fun t ↦ g t - harmonicMinimizer α s T x y t) := by
  obtain ⟨hg_ac, hdg_lp, hgs, hgT⟩ := hg
  let g₀ := harmonicMinimizer α s T x y
  let η : ℝ → ℝ := fun t ↦ g t - g₀ t
  obtain ⟨hg₀_ac, hdg₀_lp, hg₀s, hg₀T⟩ := isBoundaryAC_harmonicMinimizer (x := x) (y := y) hα hsT
  have hη_ac : AbsolutelyContinuousOnInterval η s T := hg_ac.sub hg₀_ac
  have hηs : η s = 0 := by dsimp only [η, g₀]; rw [hgs, hg₀s, sub_self]
  have hηT : η T = 0 := by dsimp only [η, g₀]; rw [hgT, hg₀T, sub_self]
  have hdη_ae : ∀ᵐ t, t ∈ uIcc s T → deriv η t = deriv g t - deriv g₀ t := by
    filter_upwards [hg_ac.ae_differentiableAt] with t ht ht_mem
    dsimp only [g₀]
    rw [deriv_harmonicMinimizer]
    exact ((ht ht_mem).hasDerivAt.sub (hasDerivAt_harmonicMinimizer α s T x y t)).deriv
  have hdη_ae_Icc : deriv η =ᵐ[volume.restrict (Icc s T)] fun t ↦ deriv g t - deriv g₀ t := by
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hdη_ae] with t ht ht_mem
    rw [uIcc_of_le hsT.le] at ht
    exact ht ht_mem
  have hdη_lp : MemLp (deriv η) 2 (volume.restrict (Icc s T)) :=
    (hdg_lp.sub hdg₀_lp).ae_eq hdη_ae_Icc.symm
  have hdg₀_ac : AbsolutelyContinuousOnInterval (deriv g₀) s T :=
    (contDiff_deriv_harmonicMinimizer α s T x y (n := 1)).contDiffOn.absolutelyContinuousOnInterval
  have hibp : ∫ t in s..T, deriv g₀ t * deriv η t = -(α ^ 2 * ∫ t in s..T, g₀ t * η t) := by
    rw [hdg₀_ac.integral_mul_deriv_eq_deriv_mul hη_ac, hηs, hηT, mul_zero, mul_zero, sub_self,
      zero_sub, ← intervalIntegral.integral_const_mul]
    congr 1
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [(hasDerivAt_deriv_harmonicMinimizer α s T x y t).deriv, mul_assoc]
  have hint_dg₀2 := intervalIntegrable_sq_of_memLp_two hsT.le hdg₀_lp
  have hint_dη2 := intervalIntegrable_sq_of_memLp_two hsT.le hdη_lp
  have hint_cross := intervalIntegrable_mul_of_memLp_two hsT.le hdg₀_lp hdη_lp
  have hderiv_split : ∫ t in s..T, (deriv g t) ^ 2 =
      (∫ t in s..T, (deriv g₀ t) ^ 2) + 2 * (∫ t in s..T, deriv g₀ t * deriv η t) +
        (∫ t in s..T, (deriv η t) ^ 2) := by
    have hae : ∀ᵐ t, t ∈ uIoc s T →
        (deriv g t) ^ 2 = (deriv g₀ t) ^ 2 + 2 * (deriv g₀ t * deriv η t) + (deriv η t) ^ 2 := by
      filter_upwards [hdη_ae] with t ht ht_mem
      have heq := ht (uIoc_subset_uIcc ht_mem)
      rw [heq]; ring
    rw [intervalIntegral.integral_congr_ae hae,
      intervalIntegral.integral_add (hint_dg₀2.add (hint_cross.const_mul 2)) hint_dη2,
      intervalIntegral.integral_add hint_dg₀2 (hint_cross.const_mul 2),
      intervalIntegral.integral_const_mul]
  have hg_cont : ContinuousOn g (Icc s T) := by
    simpa [uIcc_of_le hsT.le] using hg_ac.continuousOn
  have hg₀_cont : ContinuousOn g₀ (Icc s T) :=
    (contDiff_harmonicMinimizer α s T x y (n := 0)).continuous.continuousOn
  have hη_cont : ContinuousOn η (Icc s T) := hg_cont.sub hg₀_cont
  have hint_g₀2 : IntervalIntegrable (fun t ↦ g₀ t ^ 2) volume s T :=
    (hg₀_cont.pow 2).intervalIntegrable_of_Icc hsT.le
  have hint_η2 : IntervalIntegrable (fun t ↦ η t ^ 2) volume s T :=
    (hη_cont.pow 2).intervalIntegrable_of_Icc hsT.le
  have hint_g₀η : IntervalIntegrable (fun t ↦ g₀ t * η t) volume s T :=
    (hg₀_cont.mul hη_cont).intervalIntegrable_of_Icc hsT.le
  have hval_split : ∫ t in s..T, (g t) ^ 2 =
      (∫ t in s..T, (g₀ t) ^ 2) + 2 * (∫ t in s..T, g₀ t * η t) + (∫ t in s..T, (η t) ^ 2) := by
    have hpt : ∀ t ∈ uIcc s T, g t ^ 2 = g₀ t ^ 2 + 2 * (g₀ t * η t) + η t ^ 2 := fun _ _ ↦ by
      dsimp only [η]; ring
    rw [intervalIntegral.integral_congr hpt,
      intervalIntegral.integral_add (hint_g₀2.add (hint_g₀η.const_mul 2)) hint_η2,
      intervalIntegral.integral_add hint_g₀2 (hint_g₀η.const_mul 2),
      intervalIntegral.integral_const_mul]
  rw [← harmonicAction_harmonicMinimizer hα hsT]
  change harmonicAction α s T g = harmonicAction α s T g₀ + harmonicAction α s T η
  rw [harmonicAction_def α s T g, harmonicAction_def α s T g₀, harmonicAction_def α s T η,
    hderiv_split, hval_split, hibp]
  ring

/-- Nonnegativity of `harmonicAction α s T g` whenever `s ≤ T`. -/
theorem harmonicAction_nonneg (α : ℝ) {s T : ℝ} (hsT : s ≤ T) (g : ℝ → ℝ) :
    0 ≤ harmonicAction α s T g := by
  rw [harmonicAction_def]
  have h1 : 0 ≤ ∫ t in s..T, (deriv g t) ^ 2 :=
    intervalIntegral.integral_nonneg hsT fun _ _ ↦ sq_nonneg _
  have h2 : 0 ≤ ∫ t in s..T, (g t) ^ 2 :=
    intervalIntegral.integral_nonneg hsT fun _ _ ↦ sq_nonneg _
  positivity

/-- Global minimality of `harmonicMinValue` over all `IsBoundaryAC s T x y` trajectories (`0 < α`,
`s < T`). -/
theorem harmonicMinValue_le_harmonicAction {α s T x y : ℝ} (hα : 0 < α) (hsT : s < T)
    {g : ℝ → ℝ} (hg : IsBoundaryAC s T x y g) :
    harmonicMinValue α s T x y ≤ harmonicAction α s T g := by
  rw [harmonicAction_eq_add_sub hα hsT hg]
  linarith [harmonicAction_nonneg α hsT.le (fun t ↦ g t - harmonicMinimizer α s T x y t)]

/-- Pointwise uniqueness on `[s, T]` of the minimizer of `harmonicAction`: if `g` is admissible
and achieves `harmonicMinValue α s T x y`, then `g` coincides with `harmonicMinimizer α s T x y`
everywhere on `[s, T]`. -/
theorem eqOn_harmonicMinimizer_of_harmonicAction_eq {α s T x y : ℝ} (hα : 0 < α) (hsT : s < T)
    {g : ℝ → ℝ} (hg : IsBoundaryAC s T x y g)
    (heq : harmonicAction α s T g = harmonicMinValue α s T x y) :
    EqOn g (harmonicMinimizer α s T x y) (Icc s T) := by
  let η : ℝ → ℝ := fun t ↦ g t - harmonicMinimizer α s T x y t
  have horth := harmonicAction_eq_add_sub hα hsT hg
  have hact0 : harmonicAction α s T η = 0 := by linarith
  rw [harmonicAction_def] at hact0
  have h1 : 0 ≤ ∫ t in s..T, (deriv η t) ^ 2 :=
    intervalIntegral.integral_nonneg hsT.le fun _ _ ↦ sq_nonneg _
  have h2 : 0 ≤ ∫ t in s..T, (η t) ^ 2 :=
    intervalIntegral.integral_nonneg hsT.le fun _ _ ↦ sq_nonneg _
  have ha2_pos : 0 < (1 / 2 : ℝ) * α ^ 2 := by positivity
  have hint0 : ∫ t in s..T, (η t) ^ 2 = 0 := by nlinarith
  have hg_cont : ContinuousOn g (Icc s T) := by
    simpa [uIcc_of_le hsT.le] using hg.1.continuousOn
  have hg₀_cont : ContinuousOn (harmonicMinimizer α s T x y) (Icc s T) :=
    (contDiff_harmonicMinimizer α s T x y (n := 0)).continuous.continuousOn
  have hη0 := eqOn_zero_Icc_of_continuousOn_of_integral_sq_eq_zero hsT (hg_cont.sub hg₀_cont) hint0
  exact fun t ht ↦ sub_eq_zero.mp (hη0 ht)

/-- Exact infimum identity for the boundary-value hyperbolic variational problem (`0 < α`,
`s < T`). -/
theorem csInf_harmonicAction {α s T x y : ℝ} (hα : 0 < α) (hsT : s < T) :
    sInf (harmonicAction α s T '' {g | IsBoundaryAC s T x y g}) =
      harmonicMinValue α s T x y := by
  have hmem : harmonicMinValue α s T x y ∈ harmonicAction α s T '' {g | IsBoundaryAC s T x y g} :=
    ⟨harmonicMinimizer α s T x y, isBoundaryAC_harmonicMinimizer hα hsT,
      harmonicAction_harmonicMinimizer hα hsT⟩
  refine le_antisymm (csInf_le ⟨harmonicMinValue α s T x y, ?_⟩ hmem)
    (le_csInf ⟨harmonicMinValue α s T x y, hmem⟩ ?_) <;>
  · rintro _ ⟨g, hg, rfl⟩
    exact harmonicMinValue_le_harmonicAction hα hsT hg

end Papers.arxiv_2509_25472
