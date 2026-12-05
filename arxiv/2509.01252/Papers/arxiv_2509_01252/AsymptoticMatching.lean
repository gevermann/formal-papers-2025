module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Baruch Meerson, "Short-time blowup
   statistics of a Brownian particle in repulsive potentials", arXiv:2509.01252 (v1),
   https://arxiv.org/abs/2509.01252v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2509_01252.Constants
public import Papers.arxiv_2509_01252.WKBTheory

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Even/Odd Regimes, Internal Boundary-Layer Matching, and Overlap Validity

This module formalizes the case split between even and odd potential powers $n \ge 2$, the
odd-$n$ internal boundary-layer solution $\Pi_{<}(x) = C \cosh(\sqrt{s}\, x)$, the small-$x$
asymptotic expansion of the WKB action $S(s, x)$ inside the overlap region
$s^{-1/2} \ll x \ll s^{1/(2n)}$, the matched amplitude
$C(s, n) = \sqrt{2} \exp(-A_n s^{(n+1)/(2n)})$, the unified zero-start generating function
$\Pi_0(s, n)$, and the $n = 3$ quartic evaluation.

## Main declarations

- `IsInternalODE` / `internalSol` / `hasDerivAt_internalSol` / `internalSol_satisfies_ode` /
  `internalSol_deriv_zero`: internal boundary-layer ODE $\Pi''(x) = s \Pi(x)$, its symmetric
  solution $\Pi_{<}(x) = C \cosh(\sqrt{s}\, x)$, and the Neumann condition $\Pi_{<}'(0) = 0$.
- `internalSol_asymp_right`: large-$(\sqrt{s}\, x)$ asymptotic
  $\Pi_{<}(x) \sim \frac{C}{2} e^{\sqrt{s}\, x}$ as $x \to +\infty$.
- `internal_neglected_ratio_le`: bound showing
  $|x^n \Pi_{<}'(x)| \le (|x|^n / \sqrt{s}) s |\Pi_{<}(x)|$.
- `wkbActionZero_zero_sub` / `abs_wkbActionZero_inner_sub`: quantitative error bound for
  $S_0(s, x) - (A_n s^{(n+1)/(2n)} - \sqrt{s}\, x)$ in the inner/overlap region.
- `tendsto_wkbAction_inner_zero` / `tendsto_wkbAction_inner_residual` /
  `wkbApprox_inner_asymp`: inner expansion
  $S(s, x) - (-\sqrt{s}\, x + A_n s^{(n+1)/(2n)} + \ln\sqrt{2}) \to 0$ and overlap asymptotic
  equivalence $\Pi_{\mathrm{WKB}}(s, x) \sim \frac{1}{\sqrt{2}} e^{\sqrt{s}x - A_n s^{(n+1)/(2n)}}$.
- `matchedAmplitude` / `matchedAmplitude_match` / `internalSol_equiv_wkbApprox_overlap`: matched
  amplitude $C(s, n)$ and overlap matching between internal and WKB solutions.
- `matchedZeroGenerating` / `matchedZeroGenerating_eq_unified` /
  `matchedZeroGenerating_three`: unified zero-start generating function
  $\Pi_0(s, n) = \frac{\mu_n}{\sqrt{2}} e^{-A_n s^{(n+1)/(2n)}}$ and the $n = 3$ special case.
- `tendsto_wkbActionOne_div_wkbActionZero_zero`: verification that $S_1(s, 0)/S_0(s, 0) \to 0$
  as $s \to +\infty$.

## Source correspondence

- `M2025_resub.tex` (`arXiv:2509.01252v1`), Section 3.2–3.3.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2509_01252

open Filter MeasureTheory Real
open scoped Asymptotics Topology

/-! ### Internal Boundary-Layer Equation and Symmetric Solution for Odd $n$ -/

/-- Internal boundary-layer ODE residual $\Pi''(x) = s \Pi(x)$ obtained by neglecting
$x^n \Pi'(x)$ in the backward Fokker–Planck equation for $|x| \ll s^{1/(2n)}$. -/
def IsInternalODE (s : ℝ) (PiFn : ℝ → ℝ) : Prop :=
  ∀ x : ℝ, deriv (deriv PiFn) x = s * PiFn x

/-- Defining equivalence for `IsInternalODE`. -/
@[simp]
theorem isInternalODE_iff (s : ℝ) (PiFn : ℝ → ℝ) :
    IsInternalODE s PiFn ↔ ∀ x : ℝ, deriv (deriv PiFn) x = s * PiFn x := by
  rfl

/-- Internal boundary-layer solution $\Pi_{<}(x) = C \cosh(\sqrt{s}\, x)$ satisfying the
Neumann condition $\Pi_{<}'(0) = 0$. -/
noncomputable def internalSol (C s x : ℝ) : ℝ :=
  C * Real.cosh (Real.sqrt s * x)

/-- Unapplied defining equation for `internalSol`. -/
theorem internalSol_def (C s : ℝ) :
    internalSol C s = fun x ↦ C * Real.cosh (Real.sqrt s * x) := by
  rfl

/-- Evaluation formula for `internalSol`. -/
@[simp]
theorem internalSol_apply (C s x : ℝ) :
    internalSol C s x = C * Real.cosh (Real.sqrt s * x) := by
  rfl

/-- Value of the internal solution at the origin: $\Pi_{<}(0) = C$. -/
theorem internalSol_zero (C s : ℝ) : internalSol C s 0 = C := by
  simp [internalSol]

/-- Symmetry of the internal solution: $\Pi_{<}(-x) = \Pi_{<}(x)$. -/
theorem internalSol_neg (C s x : ℝ) : internalSol C s (-x) = internalSol C s x := by
  simp [internalSol, Real.cosh_neg]

/-- First spatial derivative of `internalSol C s`. -/
theorem hasDerivAt_internalSol (C s x : ℝ) :
    HasDerivAt (internalSol C s) (C * Real.sqrt s * Real.sinh (Real.sqrt s * x)) x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ Real.sqrt s * y) (Real.sqrt s) x := by
    simpa using (hasDerivAt_id x).const_mul (Real.sqrt s)
  have h2 := (Real.hasDerivAt_cosh (Real.sqrt s * x)).comp x h1
  have h3 := h2.const_mul C
  have hfun : internalSol C s = fun y ↦ C * (Real.cosh ∘ fun z ↦ Real.sqrt s * z) y := by
    ext y
    rfl
  rw [hfun]
  convert h3 using 1
  ring

/-- The internal solution satisfies the Neumann boundary condition $\Pi_{<}'(0) = 0$. -/
theorem internalSol_deriv_zero (C s : ℝ) : deriv (internalSol C s) 0 = 0 := by
  rw [(hasDerivAt_internalSol C s 0).deriv]
  simp

/-- The internal solution satisfies the internal boundary-layer ODE $\Pi''(x) = s \Pi(x)$
for every $s \ge 0$ and every amplitude $C \in \mathbb{R}$. -/
theorem internalSol_satisfies_ode (C : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    IsInternalODE s (internalSol C s) := by
  have hderiv1 : deriv (internalSol C s) =
      fun y ↦ C * Real.sqrt s * Real.sinh (Real.sqrt s * y) := by
    ext y
    exact (hasDerivAt_internalSol C s y).deriv
  intro x
  rw [hderiv1]
  have h1 : HasDerivAt (fun y : ℝ ↦ Real.sqrt s * y) (Real.sqrt s) x := by
    simpa using (hasDerivAt_id x).const_mul (Real.sqrt s)
  have h2 : HasDerivAt (fun y : ℝ ↦ C * Real.sqrt s * Real.sinh (Real.sqrt s * y))
      (C * Real.sqrt s * (Real.cosh (Real.sqrt s * x) * Real.sqrt s)) x :=
    ((Real.hasDerivAt_sinh (Real.sqrt s * x)).comp x h1).const_mul (C * Real.sqrt s)
  rw [h2.deriv]
  calc
    C * Real.sqrt s * (Real.cosh (Real.sqrt s * x) * Real.sqrt s)
      = C * (Real.sqrt s * Real.sqrt s) * Real.cosh (Real.sqrt s * x) := by ring
    _ = s * internalSol C s x := by
      rw [Real.mul_self_sqrt hs, internalSol_apply]
      ring

/-- Exact residual ratio of the internal solution relative to $\frac{C}{2} e^{\sqrt{s}\, x}$:
$\Pi_{<}(x) / (\frac{C}{2} e^{\sqrt{s}\, x}) = 1 + e^{-2\sqrt{s}\, x}$. -/
theorem internalSol_ratio_exp {C : ℝ} (hC : C ≠ 0) (s x : ℝ) :
    internalSol C s x / ((C / 2) * Real.exp (Real.sqrt s * x)) =
      1 + Real.exp (-2 * Real.sqrt s * x) := by
  have hexp_ne : Real.exp (Real.sqrt s * x) ≠ 0 := Real.exp_ne_zero _
  have hcosh : Real.cosh (Real.sqrt s * x) =
      (Real.exp (Real.sqrt s * x) + Real.exp (-(Real.sqrt s * x))) / 2 :=
    Real.cosh_eq (Real.sqrt s * x)
  have hmul : Real.exp (-(Real.sqrt s * x)) =
      Real.exp (-2 * Real.sqrt s * x) * Real.exp (Real.sqrt s * x) := by
    rw [← Real.exp_add]
    congr 1
    ring
  simp only [internalSol]
  rw [hcosh, hmul]
  field_simp [hC, hexp_ne]

/-- Large-$(\sqrt{s}\, x)$ asymptotic of the internal boundary-layer solution: for $C \ne 0$ and
$s > 0$, $\Pi_{<}(x) \sim \frac{C}{2} e^{\sqrt{s}\, x}$ as $x \to +\infty$ (and uniformly in the
overlap scaling $\sqrt{s}\, x \to +\infty$). -/
theorem internalSol_asymp_right {C : ℝ} (hC : C ≠ 0) {s : ℝ} (hs : 0 < s) :
    Asymptotics.IsEquivalent atTop (internalSol C s)
      (fun x ↦ (C / 2) * Real.exp (Real.sqrt s * x)) := by
  have hrhs_ne : ∀ᶠ x in atTop, (C / 2) * Real.exp (Real.sqrt s * x) ≠ 0 :=
    Filter.Eventually.of_forall fun _ ↦
      mul_ne_zero (div_ne_zero hC two_ne_zero) (Real.exp_ne_zero _)
  rw [Asymptotics.isEquivalent_iff_tendsto_one hrhs_ne]
  have hsqrt : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
  have hlin : Tendsto (fun x : ℝ ↦ -2 * Real.sqrt s * x) atTop atBot :=
    Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id
  have hexp : Tendsto (fun x : ℝ ↦ 1 + Real.exp (-2 * Real.sqrt s * x)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (Real.tendsto_exp_atBot.comp hlin)
  refine hexp.congr' ?_
  filter_upwards with x
  exact (internalSol_ratio_exp hC s x).symm

/-- For fixed $s > 0$, the neglected drift term $|x^n \Pi_{<}'(x)| / (s \Pi_{<}(x))$ is bounded
by $|x|^n / \sqrt{s}$, justifying the internal approximation on $|x| \ll s^{1/(2n)}$. -/
theorem internal_neglected_ratio_le (C : ℝ) {s : ℝ} (hs : 0 < s) (n : ℕ) (x : ℝ) :
    |x ^ n * deriv (internalSol C s) x| ≤
      (|x| ^ n / Real.sqrt s) * (s * |internalSol C s x|) := by
  have hsqrt : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
  rw [(hasDerivAt_internalSol C s x).deriv]
  have hsinh_le : |Real.sinh (Real.sqrt s * x)| ≤ Real.cosh (Real.sqrt s * x) := by
    have h1 : Real.sinh (Real.sqrt s * x) < Real.cosh (Real.sqrt s * x) :=
      Real.sinh_lt_cosh (Real.sqrt s * x)
    have h2 : -Real.cosh (Real.sqrt s * x) < Real.sinh (Real.sqrt s * x) := by
      have := Real.sinh_lt_cosh (-(Real.sqrt s * x))
      rw [Real.sinh_neg, Real.cosh_neg] at this
      linarith
    exact abs_le.mpr ⟨h2.le, h1.le⟩
  have hcosh_pos : 0 < Real.cosh (Real.sqrt s * x) := Real.cosh_pos _
  simp only [internalSol, abs_mul, abs_pow, abs_of_pos hsqrt, abs_of_pos hcosh_pos]
  calc
    |x| ^ n * (|C| * Real.sqrt s * |Real.sinh (Real.sqrt s * x)|)
      ≤ |x| ^ n * (|C| * Real.sqrt s * Real.cosh (Real.sqrt s * x)) := by gcongr
    _ = (|x| ^ n / Real.sqrt s) * (s * (|C| * Real.cosh (Real.sqrt s * x))) := by
      have hss : Real.sqrt s ^ 2 = s := Real.sq_sqrt hs.le
      field_simp [hsqrt.ne']
      rw [hss]

/-! ### Inner Asymptotic Expansion of $S(s, x)$ and Matching in the Overlap Region -/

/-- Exact integral representation of the leading-action deviation from the origin:
$S_0(s, 0) - S_0(s, x) = \int_0^x \frac{1}{2}(\sqrt{t^{2n} + 4s} - t^n)\,dt$ for $n \ge 2$,
$s > 0$, and $x \in \mathbb{R}$. -/
theorem wkbActionZero_zero_sub {n : ℕ} (hn : 2 ≤ n) {s : ℝ} (hs : 0 < s) (x : ℝ) :
    wkbActionZero n s 0 - wkbActionZero n s x =
      ∫ t in (0 : ℝ)..x, (Real.sqrt (t ^ (2 * n) + 4 * s) - t ^ n) / 2 := by
  have hint : Continuous (fun t : ℝ ↦ (Real.sqrt (t ^ (2 * n) + 4 * s) - t ^ n) / 2) := by
    fun_prop
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) x,
      HasDerivAt (fun y : ℝ ↦ -wkbActionZero n s y)
        ((Real.sqrt (t ^ (2 * n) + 4 * s) - t ^ n) / 2) t := by
    intro t _
    have h := (hasDerivAt_wkbActionZero hn hs t).neg
    convert h using 1
    rw [wkbDerivZero_apply]
    ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hint.intervalIntegrable 0 x)
  rw [hftc]
  ring

/-- Quantitative error bound for the leading WKB action in the inner/overlap region $x \ge 0$:
$|S_0(s, x) - (A_n s^{(n+1)/(2n)} - \sqrt{s}\, x)| \le
\frac{x^{n+1}}{2(n+1)} + \frac{x^{2n+1}}{4(2n+1)\sqrt{s}}$. -/
theorem abs_wkbActionZero_inner_sub {n : ℕ} (hn : 2 ≤ n) {s : ℝ} (hs : 0 < s) {x : ℝ}
    (hx : 0 ≤ x) :
    |wkbActionZero n s x -
        (actionConst n * s ^ (((n : ℝ) + 1) / (2 * (n : ℝ))) - Real.sqrt s * x)| ≤
      x ^ (n + 1) / (2 * (n : ℝ) + 2) +
        x ^ (2 * n + 1) / (4 * (2 * (n : ℝ) + 1) * Real.sqrt s) := by
  have hsqrt_s : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
  have hdiff_eq :
      wkbActionZero n s x -
          (actionConst n * s ^ (((n : ℝ) + 1) / (2 * (n : ℝ))) - Real.sqrt s * x) =
        ∫ t in (0 : ℝ)..x,
          (t ^ n / 2 - (Real.sqrt (t ^ (2 * n) + 4 * s) - 2 * Real.sqrt s) / 2) := by
    rw [← wkbActionZero_zero hn hs, show (wkbActionZero n s 0 - Real.sqrt s * x) =
      wkbActionZero n s 0 - ∫ _t in (0 : ℝ)..x, Real.sqrt s by
        rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm]]
    have hsub := wkbActionZero_zero_sub hn hs x
    have hf1 : IntervalIntegrable (fun _t : ℝ ↦ Real.sqrt s) volume 0 x :=
      continuous_const.intervalIntegrable 0 x
    have hf2 : IntervalIntegrable (fun t : ℝ ↦ (Real.sqrt (t ^ (2 * n) + 4 * s) - t ^ n) / 2)
        volume 0 x := by
      have hc : Continuous (fun t : ℝ ↦ (Real.sqrt (t ^ (2 * n) + 4 * s) - t ^ n) / 2) := by
        fun_prop
      exact hc.intervalIntegrable 0 x
    have hneg : wkbActionZero n s x - (wkbActionZero n s 0 - ∫ _t in (0 : ℝ)..x, Real.sqrt s) =
        (∫ _t in (0 : ℝ)..x, Real.sqrt s) -
          ∫ t in (0 : ℝ)..x, (Real.sqrt (t ^ (2 * n) + 4 * s) - t ^ n) / 2 := by linarith
    rw [hneg, ← intervalIntegral.integral_sub hf1 hf2]
    congr 1
    ext t
    ring
  have hpt : ∀ t ∈ Set.Icc (0 : ℝ) x,
      |t ^ n / 2 - (Real.sqrt (t ^ (2 * n) + 4 * s) - 2 * Real.sqrt s) / 2| ≤
        t ^ n / 2 + t ^ (2 * n) / (4 * Real.sqrt s) := by
    intro t ht
    have ht_nn : 0 ≤ t := ht.1
    have hrad_ge : 4 * s ≤ t ^ (2 * n) + 4 * s := by
      have hp : 0 ≤ t ^ (2 * n) := pow_nonneg ht_nn _
      linarith
    have h2sqrt : 2 * Real.sqrt s = Real.sqrt (4 * s) := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4) s,
        show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hsqrt_ge : 2 * Real.sqrt s ≤ Real.sqrt (t ^ (2 * n) + 4 * s) := by
      rw [h2sqrt]
      exact Real.sqrt_le_sqrt hrad_ge
    have hsq1 : Real.sqrt (t ^ (2 * n) + 4 * s) ^ 2 = t ^ (2 * n) + 4 * s :=
      Real.sq_sqrt (by positivity)
    have hsq2 : (2 * Real.sqrt s) ^ 2 = 4 * s := by
      rw [mul_pow, Real.sq_sqrt hs.le]
      ring
    have hsum_ge : 4 * Real.sqrt s ≤ Real.sqrt (t ^ (2 * n) + 4 * s) + 2 * Real.sqrt s := by
      linarith
    have hdiff_mul : (Real.sqrt (t ^ (2 * n) + 4 * s) - 2 * Real.sqrt s) *
        (Real.sqrt (t ^ (2 * n) + 4 * s) + 2 * Real.sqrt s) = t ^ (2 * n) := by
      linear_combination hsq1 - hsq2
    have hsqrt_diff_le : (Real.sqrt (t ^ (2 * n) + 4 * s) - 2 * Real.sqrt s) / 2 ≤
        t ^ (2 * n) / (4 * Real.sqrt s) := by
      have h1 : (Real.sqrt (t ^ (2 * n) + 4 * s) - 2 * Real.sqrt s) * (4 * Real.sqrt s) ≤
          t ^ (2 * n) := by
        calc
          (Real.sqrt (t ^ (2 * n) + 4 * s) - 2 * Real.sqrt s) * (4 * Real.sqrt s)
            ≤ (Real.sqrt (t ^ (2 * n) + 4 * s) - 2 * Real.sqrt s) *
                (Real.sqrt (t ^ (2 * n) + 4 * s) + 2 * Real.sqrt s) :=
              mul_le_mul_of_nonneg_left hsum_ge (sub_nonneg.mpr hsqrt_ge)
          _ = t ^ (2 * n) := hdiff_mul
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      linarith
    have hsqrt_diff_nn : 0 ≤ (Real.sqrt (t ^ (2 * n) + 4 * s) - 2 * Real.sqrt s) / 2 := by
      linarith
    have htn_nn : 0 ≤ t ^ n / 2 := by positivity
    calc
      |t ^ n / 2 - (Real.sqrt (t ^ (2 * n) + 4 * s) - 2 * Real.sqrt s) / 2|
        ≤ |t ^ n / 2| + |(Real.sqrt (t ^ (2 * n) + 4 * s) - 2 * Real.sqrt s) / 2| := abs_sub _ _
      _ = t ^ n / 2 + (Real.sqrt (t ^ (2 * n) + 4 * s) - 2 * Real.sqrt s) / 2 := by
        rw [abs_of_nonneg htn_nn, abs_of_nonneg hsqrt_diff_nn]
      _ ≤ t ^ n / 2 + t ^ (2 * n) / (4 * Real.sqrt s) := by gcongr
  have hint_lhs : IntervalIntegrable
      (fun t : ℝ ↦ t ^ n / 2 - (Real.sqrt (t ^ (2 * n) + 4 * s) - 2 * Real.sqrt s) / 2)
      volume 0 x := by
    have hc : Continuous
        (fun t : ℝ ↦ t ^ n / 2 - (Real.sqrt (t ^ (2 * n) + 4 * s) - 2 * Real.sqrt s) / 2) := by
      fun_prop
    exact hc.intervalIntegrable 0 x
  have hint_rhs : IntervalIntegrable (fun t : ℝ ↦ t ^ n / 2 + t ^ (2 * n) / (4 * Real.sqrt s))
      volume 0 x :=
    (((continuous_pow n).div_const 2).add
      ((continuous_pow (2 * n)).div_const (4 * Real.sqrt s))).intervalIntegrable 0 x
  have hmono : ∫ t in (0 : ℝ)..x,
      |t ^ n / 2 - (Real.sqrt (t ^ (2 * n) + 4 * s) - 2 * Real.sqrt s) / 2| ≤
      ∫ t in (0 : ℝ)..x, (t ^ n / 2 + t ^ (2 * n) / (4 * Real.sqrt s)) := by
    refine intervalIntegral.integral_mono_on hx hint_lhs.abs hint_rhs fun t ht ↦ hpt t ht
  have hint_eval : ∫ t in (0 : ℝ)..x, (t ^ n / 2 + t ^ (2 * n) / (4 * Real.sqrt s)) =
      x ^ (n + 1) / (2 * (n : ℝ) + 2) +
        x ^ (2 * n + 1) / (4 * (2 * (n : ℝ) + 1) * Real.sqrt s) := by
    have hp1 : IntervalIntegrable (fun t : ℝ ↦ t ^ n / 2) volume 0 x :=
      ((continuous_pow n).div_const 2).intervalIntegrable 0 x
    have hp2 : IntervalIntegrable (fun t : ℝ ↦ t ^ (2 * n) / (4 * Real.sqrt s)) volume 0 x :=
      ((continuous_pow (2 * n)).div_const _).intervalIntegrable 0 x
    have hden1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have hden2 : 2 * (n : ℝ) + 1 ≠ 0 := by positivity
    have hsqrt_ne : Real.sqrt s ≠ 0 := hsqrt_s.ne'
    rw [intervalIntegral.integral_add hp1 hp2, intervalIntegral.integral_div,
      intervalIntegral.integral_div, integral_pow, integral_pow]
    simp only [zero_pow (Nat.succ_ne_zero _), sub_zero]
    push_cast
    field_simp [hden1, hden2, hsqrt_ne]
  rw [hdiff_eq]
  calc
    |∫ t in (0 : ℝ)..x, (t ^ n / 2 - (Real.sqrt (t ^ (2 * n) + 4 * s) - 2 * Real.sqrt s) / 2)|
      = ‖∫ t in (0 : ℝ)..x,
          (t ^ n / 2 - (Real.sqrt (t ^ (2 * n) + 4 * s) - 2 * Real.sqrt s) / 2)‖ :=
        (Real.norm_eq_abs _).symm
    _ ≤ ∫ t in (0 : ℝ)..x,
          ‖t ^ n / 2 - (Real.sqrt (t ^ (2 * n) + 4 * s) - 2 * Real.sqrt s) / 2‖ :=
        intervalIntegral.norm_integral_le_integral_norm hx
    _ = ∫ t in (0 : ℝ)..x,
          |t ^ n / 2 - (Real.sqrt (t ^ (2 * n) + 4 * s) - 2 * Real.sqrt s) / 2| := by
        simp only [Real.norm_eq_abs]
    _ ≤ ∫ t in (0 : ℝ)..x, (t ^ n / 2 + t ^ (2 * n) / (4 * Real.sqrt s)) := hmono
    _ = x ^ (n + 1) / (2 * (n : ℝ) + 2) +
          x ^ (2 * n + 1) / (4 * (2 * (n : ℝ) + 1) * Real.sqrt s) := hint_eval

/-- Continuity of the combined WKB action `wkbAction n s` at every point for $n \ge 2$ and
$s > 0$. -/
theorem continuous_wkbAction {n : ℕ} (hn : 2 ≤ n) {s : ℝ} (hs : 0 < s) :
    Continuous (wkbAction n s) := by
  have hc0 : Continuous (wkbActionZero n s) :=
    continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_wkbActionZero hn hs x).continuousAt
  have hc1 : Continuous (wkbActionOne n s) :=
    continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_wkbActionOne hn hs x).continuousAt
  have hfn : wkbAction n s = fun x ↦ wkbActionZero n s x + wkbActionOne n s x :=
    wkbAction_def n s
  rw [hfn]
  exact hc0.add hc1

/-- Local inner-region limit: for fixed $n \ge 2$ and $s > 0$, as $x \to 0$,
$S(s, x) - (-\sqrt{s}\, x + A_n s^{(n+1)/(2n)} + \ln\sqrt{2}) \to 0$. -/
theorem tendsto_wkbAction_inner_zero {n : ℕ} (hn : 2 ≤ n) {s : ℝ} (hs : 0 < s) :
    Tendsto (fun x : ℝ ↦
        wkbAction n s x -
          (-Real.sqrt s * x + actionConst n * s ^ (((n : ℝ) + 1) / (2 * (n : ℝ))) +
            Real.log (Real.sqrt 2)))
      (𝓝 (0 : ℝ)) (𝓝 0) := by
  have hcont : ContinuousAt (fun x : ℝ ↦
      wkbAction n s x -
        (-Real.sqrt s * x + actionConst n * s ^ (((n : ℝ) + 1) / (2 * (n : ℝ))) +
          Real.log (Real.sqrt 2))) 0 :=
    (continuous_wkbAction hn hs).continuousAt.sub
      (((continuous_const.mul continuous_id).add continuous_const).add
        continuous_const).continuousAt
  have h0 : wkbAction n s 0 -
      (-Real.sqrt s * 0 + actionConst n * s ^ (((n : ℝ) + 1) / (2 * (n : ℝ))) +
        Real.log (Real.sqrt 2)) = 0 := by
    rw [wkbAction_zero hn hs]
    ring
  have ht := hcont.tendsto
  rwa [h0] at ht

/-- Overlap-scaling limit for the subleading WKB action: as $s \to +\infty$, for any trajectory
$x(s)$ in the overlap region $x(s)^n / \sqrt{s} \to 0$, $S_1(s, x(s)) \to \ln\sqrt{2}$. -/
theorem tendsto_wkbActionOne_overlap {n : ℕ} {x : ℝ → ℝ}
    (hx_lim : Tendsto (fun s : ℝ ↦ x s ^ n / Real.sqrt s) atTop (𝓝 0)) :
    Tendsto (fun s : ℝ ↦ wkbActionOne n s (x s)) atTop (𝓝 (Real.log (Real.sqrt 2))) := by
  have hrew : ∀ᶠ s : ℝ in atTop,
      wkbActionOne n s (x s) =
        (1 / 2 : ℝ) * Real.log (1 + (x s ^ n / Real.sqrt s) ^ 2 / 4 -
          (1 / 2 : ℝ) * (x s ^ n / Real.sqrt s) *
            Real.sqrt (1 + (x s ^ n / Real.sqrt s) ^ 2 / 4)) +
          Real.log (Real.sqrt 2) := by
    have hu_small : ∀ᶠ s : ℝ in atTop, |x s ^ n / Real.sqrt s| < 1 := by
      have h0 := hx_lim.eventually (Metric.ball_mem_nhds 0 one_pos)
      refine h0.mono fun _ h ↦ ?_
      simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using h
    filter_upwards [eventually_gt_atTop (0 : ℝ), hu_small] with s hs hu_lt1
    have hsqrt : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
    have hss : Real.sqrt s ^ 2 = s := Real.sq_sqrt hs.le
    have h2n : x s ^ (2 * n) = (x s ^ n) ^ 2 := by
      rw [← pow_mul, mul_comm n 2]
    set u : ℝ := x s ^ n / Real.sqrt s
    have hinner : x s ^ (2 * n) + 4 * s = (4 * s) * (1 + u ^ 2 / 4) := by
      simp only [u, div_pow, hss, h2n]
      field_simp [hs.ne']
      ring
    have hsqrt_rad : Real.sqrt (x s ^ (2 * n) + 4 * s) =
        (2 * Real.sqrt s) * Real.sqrt (1 + u ^ 2 / 4) := by
      rw [hinner, Real.sqrt_mul (by positivity),
        Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4) s,
        show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have harg_eq : x s ^ (2 * n) + 4 * s - x s ^ n * Real.sqrt (x s ^ (2 * n) + 4 * s) =
        (4 * s) * (1 + u ^ 2 / 4 - (1 / 2 : ℝ) * u * Real.sqrt (1 + u ^ 2 / 4)) := by
      rw [hsqrt_rad, hinner]
      have hxn : x s ^ n = u * Real.sqrt s := by
        simp only [u]
        rw [div_mul_cancel₀ _ hsqrt.ne']
      rw [hxn]
      have hsq : Real.sqrt s * Real.sqrt s = s := Real.mul_self_sqrt hs.le
      calc
        4 * s * (1 + u ^ 2 / 4) -
            u * Real.sqrt s * (2 * Real.sqrt s * Real.sqrt (1 + u ^ 2 / 4))
          = 4 * s * (1 + u ^ 2 / 4) -
              2 * (Real.sqrt s * Real.sqrt s) * (u * Real.sqrt (1 + u ^ 2 / 4)) := by ring
        _ = 4 * s * (1 + u ^ 2 / 4 - (1 / 2 : ℝ) * u * Real.sqrt (1 + u ^ 2 / 4)) := by
            rw [hsq]; ring
    have hu_rad_pos : 0 < 1 + u ^ 2 / 4 := by positivity
    have hsq_u : Real.sqrt (1 + u ^ 2 / 4) ^ 2 = 1 + u ^ 2 / 4 := Real.sq_sqrt hu_rad_pos.le
    have hu_lt : (1 / 2 : ℝ) * u < Real.sqrt (1 + u ^ 2 / 4) := by
      have h1 : (1 / 2 : ℝ) * u < 1 := by linarith [(abs_lt.mp hu_lt1).2]
      have h2 : 1 ≤ Real.sqrt (1 + u ^ 2 / 4) := by
        nth_rw 1 [← Real.sqrt_one]
        have hu4 : (0 : ℝ) ≤ u ^ 2 / 4 := div_nonneg (sq_nonneg u) (by norm_num)
        exact Real.sqrt_le_sqrt (le_add_of_nonneg_right hu4)
      linarith
    have hfactor_pos : 0 < 1 + u ^ 2 / 4 - (1 / 2 : ℝ) * u * Real.sqrt (1 + u ^ 2 / 4) := by
      have hfac : 1 + u ^ 2 / 4 - (1 / 2 : ℝ) * u * Real.sqrt (1 + u ^ 2 / 4) =
          Real.sqrt (1 + u ^ 2 / 4) * (Real.sqrt (1 + u ^ 2 / 4) - (1 / 2 : ℝ) * u) := by
        linear_combination -hsq_u
      rw [hfac]
      exact mul_pos (Real.sqrt_pos.mpr hu_rad_pos) (sub_pos.mpr hu_lt)
    have h4s_eq : 4 * s = (Real.sqrt 2 * Real.sqrt (2 * s)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by positivity)]
      ring
    rw [wkbActionOne_apply, harg_eq, Real.log_mul (by positivity) hfactor_pos.ne', h4s_eq,
      Real.log_pow]
    push_cast
    rw [Real.log_mul (Real.sqrt_pos.mpr (by norm_num)).ne'
      (Real.sqrt_pos.mpr (by positivity)).ne']
    ring
  have harg_lim : Tendsto (fun s : ℝ ↦
      1 + (x s ^ n / Real.sqrt s) ^ 2 / 4 -
        (1 / 2 : ℝ) * (x s ^ n / Real.sqrt s) *
          Real.sqrt (1 + (x s ^ n / Real.sqrt s) ^ 2 / 4))
      atTop (𝓝 1) := by
    have h1 : Tendsto (fun s : ℝ ↦ 1 + (x s ^ n / Real.sqrt s) ^ 2 / 4) atTop (𝓝 1) := by
      have := (tendsto_const_nhds (x := (1 : ℝ))).add ((hx_lim.pow 2).div_const 4)
      simpa using this
    have h2 : Tendsto (fun s : ℝ ↦ Real.sqrt (1 + (x s ^ n / Real.sqrt s) ^ 2 / 4))
        atTop (𝓝 1) := by
      have hcomp := (Real.continuous_sqrt.continuousAt.tendsto).comp h1
      change Tendsto (fun s : ℝ ↦ Real.sqrt (1 + (x s ^ n / Real.sqrt s) ^ 2 / 4))
        atTop (𝓝 (Real.sqrt 1)) at hcomp
      rwa [Real.sqrt_one] at hcomp
    simpa using h1.sub ((tendsto_const_nhds.mul hx_lim).mul h2)
  have hlog : Tendsto (fun s : ℝ ↦
      (1 / 2 : ℝ) * Real.log (1 + (x s ^ n / Real.sqrt s) ^ 2 / 4 -
        (1 / 2 : ℝ) * (x s ^ n / Real.sqrt s) *
          Real.sqrt (1 + (x s ^ n / Real.sqrt s) ^ 2 / 4)) +
        Real.log (Real.sqrt 2))
      atTop (𝓝 (Real.log (Real.sqrt 2))) := by
    have hl := (Real.continuousAt_log one_ne_zero).tendsto.comp harg_lim
    rw [Real.log_one] at hl
    simpa using ((tendsto_const_nhds.mul hl).add tendsto_const_nhds)
  exact hlog.congr' (hrew.mono fun _ h ↦ h.symm)

/-- Overlap-scaling limit for the full WKB action $S(s, x)$: for any $n \ge 2$ and any path
$x(s) \ge 0$ in the overlap region $x(s) \ll s^{1/(2n)}$ (i.e. $x(s)^{n+1} \to 0$ and
$x(s)^n / \sqrt{s} \to 0$),
$S(s, x(s)) - (-\sqrt{s}\, x(s) + A_n s^{(n+1)/(2n)} + \ln\sqrt{2}) \to 0$ as $s \to +\infty$. -/
theorem tendsto_wkbAction_inner_residual {n : ℕ} (hn : 2 ≤ n) {x : ℝ → ℝ}
    (hx_nn : ∀ᶠ s in atTop, 0 ≤ x s)
    (hx_small1 : Tendsto (fun s : ℝ ↦ x s ^ (n + 1)) atTop (𝓝 0))
    (hx_small2 : Tendsto (fun s : ℝ ↦ x s ^ n / Real.sqrt s) atTop (𝓝 0)) :
    Tendsto (fun s : ℝ ↦
        wkbAction n s (x s) -
          (-Real.sqrt s * x s + actionConst n * s ^ (((n : ℝ) + 1) / (2 * (n : ℝ))) +
            Real.log (Real.sqrt 2)))
      atTop (𝓝 0) := by
  have h1 : Tendsto (fun s : ℝ ↦
      wkbActionZero n s (x s) -
        (actionConst n * s ^ (((n : ℝ) + 1) / (2 * (n : ℝ))) - Real.sqrt s * x s))
      atTop (𝓝 0) := by
    have hbound_lim : Tendsto (fun s : ℝ ↦
        x s ^ (n + 1) / (2 * (n : ℝ) + 2) +
          x s ^ (2 * n + 1) / (4 * (2 * (n : ℝ) + 1) * Real.sqrt s)) atTop (𝓝 0) := by
      have ha : Tendsto (fun s : ℝ ↦ x s ^ (n + 1) / (2 * (n : ℝ) + 2)) atTop (𝓝 0) := by
        simpa using hx_small1.div_const (2 * (n : ℝ) + 2)
      have hb_prod : Tendsto (fun s : ℝ ↦
          x s ^ (n + 1) * (x s ^ n / Real.sqrt s) / (4 * (2 * (n : ℝ) + 1))) atTop (𝓝 0) := by
        simpa using (hx_small1.mul hx_small2).div_const (4 * (2 * (n : ℝ) + 1))
      have hb : Tendsto (fun s : ℝ ↦
          x s ^ (2 * n + 1) / (4 * (2 * (n : ℝ) + 1) * Real.sqrt s)) atTop (𝓝 0) := by
        refine hb_prod.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
        have hsqrt_ne : Real.sqrt s ≠ 0 := (Real.sqrt_pos.mpr hs).ne'
        have hpow : x s ^ (2 * n + 1) = x s ^ (n + 1) * x s ^ n := by
          rw [← pow_add]
          congr 1
          omega
        rw [hpow]
        field_simp [hsqrt_ne]
      simpa using ha.add hb
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    refine squeeze_zero_norm' ?_ hbound_lim
    filter_upwards [eventually_gt_atTop (0 : ℝ), hx_nn] with s hs hx
    simp only [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)]
    exact abs_wkbActionZero_inner_sub hn hs hx
  have h2 : Tendsto (fun s : ℝ ↦ wkbActionOne n s (x s) - Real.log (Real.sqrt 2)) atTop (𝓝 0) := by
    have hsub := (tendsto_wkbActionOne_overlap hx_small2).sub
      (tendsto_const_nhds (x := Real.log (Real.sqrt 2)))
    simpa only [sub_self] using hsub
  have hsum := h1.add h2
  simp only [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards with s
  rw [wkbAction_apply]
  ring

/-- Inner overlap asymptotic equivalence for the WKB generating function:
along any trajectory $x(s) \ge 0$ in the overlap region $x(s)^{n + 1} \to 0$ and
$x(s)^n / \sqrt{s} \to 0$,
$\Pi_{\mathrm{WKB}}(s, x(s)) \sim \frac{1}{\sqrt{2}} \exp(\sqrt{s}\, x(s) - A_n s^{(n+1)/(2n)})$
as $s \to +\infty$. -/
theorem wkbApprox_inner_asymp {n : ℕ} (hn : 2 ≤ n) {x : ℝ → ℝ}
    (hx_nn : ∀ᶠ s in atTop, 0 ≤ x s)
    (hx_small1 : Tendsto (fun s : ℝ ↦ x s ^ (n + 1)) atTop (𝓝 0))
    (hx_small2 : Tendsto (fun s : ℝ ↦ x s ^ n / Real.sqrt s) atTop (𝓝 0)) :
    Asymptotics.IsEquivalent atTop
      (fun s : ℝ ↦ wkbApprox n s (x s))
      (fun s : ℝ ↦ (1 / Real.sqrt 2) *
        Real.exp (Real.sqrt s * x s - actionConst n * s ^ (((n : ℝ) + 1) / (2 * (n : ℝ))))) := by
  have hrhs_ne : ∀ᶠ s in atTop,
      (1 / Real.sqrt 2) *
        Real.exp (Real.sqrt s * x s - actionConst n * s ^ (((n : ℝ) + 1) / (2 * (n : ℝ)))) ≠ 0 :=
    Filter.Eventually.of_forall fun _ ↦
      mul_ne_zero (one_div_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne') (Real.exp_ne_zero _)
  rw [Asymptotics.isEquivalent_iff_tendsto_one hrhs_ne]
  have hres := tendsto_wkbAction_inner_residual hn hx_nn hx_small1 hx_small2
  have hexp_lim : Tendsto (fun s : ℝ ↦
      Real.exp (-(wkbAction n s (x s) -
        (-Real.sqrt s * x s + actionConst n * s ^ (((n : ℝ) + 1) / (2 * (n : ℝ))) +
          Real.log (Real.sqrt 2))))) atTop (𝓝 1) := by
    have h0 := (Real.continuous_exp.continuousAt.tendsto).comp hres.neg
    rwa [neg_zero, Real.exp_zero] at h0
  refine hexp_lim.congr' ?_
  filter_upwards with s
  have hsqrt2 : Real.exp (Real.log (Real.sqrt 2)) = Real.sqrt 2 :=
    Real.exp_log (Real.sqrt_pos.mpr (by norm_num))
  have hsqrt2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hexp_split :
      -(wkbAction n s (x s) -
        (-Real.sqrt s * x s + actionConst n * s ^ (((n : ℝ) + 1) / (2 * (n : ℝ))) +
          Real.log (Real.sqrt 2))) =
      (-wkbAction n s (x s)) -
        (Real.sqrt s * x s - actionConst n * s ^ (((n : ℝ) + 1) / (2 * (n : ℝ))) -
          Real.log (Real.sqrt 2)) := by ring
  change Real.exp (-(wkbAction n s (x s) -
      (-Real.sqrt s * x s + actionConst n * s ^ (((n : ℝ) + 1) / (2 * (n : ℝ))) +
        Real.log (Real.sqrt 2)))) =
    wkbApprox n s (x s) / ((1 / Real.sqrt 2) *
      Real.exp (Real.sqrt s * x s - actionConst n * s ^ (((n : ℝ) + 1) / (2 * (n : ℝ)))))
  rw [wkbApprox_apply, hexp_split, Real.exp_sub, Real.exp_sub, hsqrt2]
  field_simp [hsqrt2_ne, Real.exp_ne_zero _]

/-! ### Matched Amplitude $C(s, n)$, Unified Zero-Start Formula, and $n = 3$ Case -/

/-- Matched internal amplitude
$C(s, n) = \sqrt{2} \exp(-A_n s^{(n + 1)/(2n)})$ for odd $n \ge 3$. -/
noncomputable def matchedAmplitude (n : ℕ) (s : ℝ) : ℝ :=
  Real.sqrt 2 * Real.exp (-actionConst n * s ^ (((n : ℝ) + 1) / (2 * (n : ℝ))))

/-- Unapplied defining equation for `matchedAmplitude`. -/
theorem matchedAmplitude_def (n : ℕ) :
    matchedAmplitude n = fun s ↦
      Real.sqrt 2 * Real.exp (-actionConst n * s ^ (((n : ℝ) + 1) / (2 * (n : ℝ)))) := by
  rfl

/-- Evaluation formula for `matchedAmplitude`. -/
@[simp]
theorem matchedAmplitude_apply (n : ℕ) (s : ℝ) :
    matchedAmplitude n s =
      Real.sqrt 2 * Real.exp (-actionConst n * s ^ (((n : ℝ) + 1) / (2 * (n : ℝ)))) := by
  rfl

/-- Matching relation: substituting $C(s, n) = \sqrt{2} e^{-A_n s^{(n+1)/(2n)}}$ into the
right-tail asymptotic $\frac{C}{2} e^{\sqrt{s}\, x}$ of the internal solution recovers the inner
WKB asymptotic $\frac{1}{\sqrt{2}} \exp(\sqrt{s}\, x - A_n s^{(n+1)/(2n)})$. -/
theorem matchedAmplitude_match (n : ℕ) (s x : ℝ) :
    (matchedAmplitude n s / 2) * Real.exp (Real.sqrt s * x) =
      (1 / Real.sqrt 2) *
        Real.exp (Real.sqrt s * x - actionConst n * s ^ (((n : ℝ) + 1) / (2 * (n : ℝ)))) := by
  have hsqrt2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have h2 : (2 : ℝ) = Real.sqrt 2 * Real.sqrt 2 := (Real.mul_self_sqrt (by norm_num)).symm
  simp only [matchedAmplitude]
  rw [sub_eq_add_neg, Real.exp_add, ← neg_mul]
  calc
    Real.sqrt 2 * Real.exp (-actionConst n * s ^ (((n : ℝ) + 1) / (2 * (n : ℝ)))) / 2 *
        Real.exp (Real.sqrt s * x)
      = Real.sqrt 2 * Real.exp (-actionConst n * s ^ (((n : ℝ) + 1) / (2 * (n : ℝ)))) /
          (Real.sqrt 2 * Real.sqrt 2) * Real.exp (Real.sqrt s * x) := by
        nth_rw 3 [h2]
    _ = (1 / Real.sqrt 2) *
          (Real.exp (Real.sqrt s * x) *
            Real.exp (-actionConst n * s ^ (((n : ℝ) + 1) / (2 * (n : ℝ))))) := by
        field_simp [hsqrt2_ne]

/-- Exact overlap matching theorem for odd $n$: along any path $x(s) \ge 0$ in the overlap
window $s^{-1/2} \ll x(s) \ll s^{1/(2n)}$ (i.e. $\sqrt{s}\, x(s) \to +\infty$,
$x(s)^{n+1} \to 0$, and $x(s)^n / \sqrt{s} \to 0$, e.g. $x(s) = s^{-1/4}$), the internal
solution `internalSol (matchedAmplitude n s) s (x s)` and the WKB approximation
`wkbApprox n s (x s)` are asymptotically equivalent as $s \to +\infty$. -/
theorem internalSol_equiv_wkbApprox_overlap {n : ℕ} (hn : 2 ≤ n) {x : ℝ → ℝ}
    (hx_nn : ∀ᶠ s in atTop, 0 ≤ x s)
    (hx_large : Tendsto (fun s : ℝ ↦ Real.sqrt s * x s) atTop atTop)
    (hx_small1 : Tendsto (fun s : ℝ ↦ x s ^ (n + 1)) atTop (𝓝 0))
    (hx_small2 : Tendsto (fun s : ℝ ↦ x s ^ n / Real.sqrt s) atTop (𝓝 0)) :
    Asymptotics.IsEquivalent atTop
      (fun s : ℝ ↦ internalSol (matchedAmplitude n s) s (x s))
      (fun s : ℝ ↦ wkbApprox n s (x s)) := by
  have hleft : Asymptotics.IsEquivalent atTop
      (fun s : ℝ ↦ internalSol (matchedAmplitude n s) s (x s))
      (fun s : ℝ ↦ (matchedAmplitude n s / 2) * Real.exp (Real.sqrt s * x s)) := by
    have hrhs_ne : ∀ᶠ s in atTop, (matchedAmplitude n s / 2) * Real.exp (Real.sqrt s * x s) ≠ 0 :=
      Filter.Eventually.of_forall fun _ ↦
        mul_ne_zero (div_ne_zero
          (mul_ne_zero (Real.sqrt_pos.mpr (by norm_num)).ne' (Real.exp_ne_zero _)) two_ne_zero)
          (Real.exp_ne_zero _)
    rw [Asymptotics.isEquivalent_iff_tendsto_one hrhs_ne]
    have hlim : Tendsto (fun s : ℝ ↦ 1 + Real.exp (-2 * (Real.sqrt s * x s))) atTop (𝓝 1) := by
      have hbot := Tendsto.const_mul_atTop_of_neg (by norm_num : (-2 : ℝ) < 0) hx_large
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (Real.tendsto_exp_atBot.comp hbot)
    refine hlim.congr' ?_
    filter_upwards with s
    have hC : matchedAmplitude n s ≠ 0 :=
      mul_ne_zero (Real.sqrt_pos.mpr (by norm_num)).ne' (Real.exp_ne_zero _)
    have hr := internalSol_ratio_exp hC s (x s)
    rw [show -2 * Real.sqrt s * x s = -2 * (Real.sqrt s * x s) by ring] at hr
    exact hr.symm
  have hmid : (fun s : ℝ ↦ (matchedAmplitude n s / 2) * Real.exp (Real.sqrt s * x s)) =
      fun s : ℝ ↦ (1 / Real.sqrt 2) *
        Real.exp (Real.sqrt s * x s - actionConst n * s ^ (((n : ℝ) + 1) / (2 * (n : ℝ)))) := by
    ext s
    exact matchedAmplitude_match n s (x s)
  rw [hmid] at hleft
  exact hleft.trans (wkbApprox_inner_asymp hn hx_nn hx_small1 hx_small2).symm

/-- Unified large-$s$ zero-position generating function $\Pi_0(s, n)$: equals
`wkbApprox n s 0` for even $n$ and `internalSol (matchedAmplitude n s) s 0` for odd $n$. -/
noncomputable def matchedZeroGenerating (n : ℕ) (s : ℝ) : ℝ :=
  if Even n then wkbApprox n s 0 else internalSol (matchedAmplitude n s) s 0

/-- Unapplied defining equation for `matchedZeroGenerating`. -/
theorem matchedZeroGenerating_def (n : ℕ) :
    matchedZeroGenerating n = fun s ↦
      if Even n then wkbApprox n s 0 else internalSol (matchedAmplitude n s) s 0 := by
  rfl

/-- Evaluation formula for `matchedZeroGenerating`. -/
@[simp]
theorem matchedZeroGenerating_apply (n : ℕ) (s : ℝ) :
    matchedZeroGenerating n s =
      if Even n then wkbApprox n s 0 else internalSol (matchedAmplitude n s) s 0 := by
  rfl

/-- Unified evaluation of the zero-position generating function for all $n \ge 2$ and $s > 0$:
$\Pi_0(s, n) = \frac{\mu_n}{\sqrt{2}} \exp(-A_n s^{(n+1)/(2n)})$. -/
theorem matchedZeroGenerating_eq_unified {n : ℕ} (hn : 2 ≤ n) {s : ℝ} (hs : 0 < s) :
    matchedZeroGenerating n s =
      (multiplicityConst n / Real.sqrt 2) *
        Real.exp (-actionConst n * s ^ (((n : ℝ) + 1) / (2 * (n : ℝ)))) := by
  by_cases he : Even n
  · have hμ : multiplicityConst n = 1 := by simp [multiplicityConst_apply, he]
    simp only [matchedZeroGenerating, he, ↓reduceIte, hμ, wkbApprox_zero hn hs]
  · have hμ : multiplicityConst n = 2 := by simp [multiplicityConst_apply, he]
    have hsqrt2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have h2 : (2 : ℝ) = Real.sqrt 2 * Real.sqrt 2 := (Real.mul_self_sqrt (by norm_num)).symm
    simp only [matchedZeroGenerating, he, ↓reduceIte, hμ, internalSol_zero, matchedAmplitude]
    calc
      Real.sqrt 2 * Real.exp (-actionConst n * s ^ (((n : ℝ) + 1) / (2 * (n : ℝ))))
        = ((Real.sqrt 2 * Real.sqrt 2) / Real.sqrt 2) *
            Real.exp (-actionConst n * s ^ (((n : ℝ) + 1) / (2 * (n : ℝ)))) := by
          field_simp [hsqrt2_ne]
      _ = (2 / Real.sqrt 2) *
            Real.exp (-actionConst n * s ^ (((n : ℝ) + 1) / (2 * (n : ℝ)))) := by
          rw [← h2]

/-- Quartic ($n = 3$) special case of the zero-position generating function:
$\Pi_0(s, 3) = \sqrt{2} \exp(-A_3 s^{2/3})$ with
$A_3 = \frac{\Gamma(1/6)\Gamma(1/3)}{2^{8/3}\sqrt{\pi}}$. -/
theorem matchedZeroGenerating_three {s : ℝ} (hs : 0 < s) :
    matchedZeroGenerating 3 s =
      Real.sqrt 2 *
        Real.exp (-(Real.Gamma (1 / 6) * Real.Gamma (1 / 3) /
          ((2 : ℝ) ^ ((8 : ℝ) / 3) * Real.sqrt Real.pi)) * s ^ ((2 : ℝ) / 3)) := by
  rw [matchedZeroGenerating_eq_unified (by norm_num : 2 ≤ 3) hs, actionConst_three]
  have hodd : ¬Even 3 := by decide
  have hμ : multiplicityConst 3 = 2 := by simp [multiplicityConst_apply, hodd]
  have hsqrt2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have h2 : (2 : ℝ) = Real.sqrt 2 * Real.sqrt 2 := (Real.mul_self_sqrt (by norm_num)).symm
  have hexp : (((3 : ℕ) : ℝ) + 1) / (2 * ((3 : ℕ) : ℝ)) = (2 : ℝ) / 3 := by norm_num
  rw [hμ, hexp]
  calc
    (2 / Real.sqrt 2) *
        Real.exp (-(Real.Gamma (1 / 6) * Real.Gamma (1 / 3) /
          ((2 : ℝ) ^ ((8 : ℝ) / 3) * Real.sqrt Real.pi)) * s ^ ((2 : ℝ) / 3))
      = ((Real.sqrt 2 * Real.sqrt 2) / Real.sqrt 2) *
          Real.exp (-(Real.Gamma (1 / 6) * Real.Gamma (1 / 3) /
            ((2 : ℝ) ^ ((8 : ℝ) / 3) * Real.sqrt Real.pi)) * s ^ ((2 : ℝ) / 3)) := by
          rw [← h2]
    _ = Real.sqrt 2 *
          Real.exp (-(Real.Gamma (1 / 6) * Real.Gamma (1 / 3) /
            ((2 : ℝ) ^ ((8 : ℝ) / 3) * Real.sqrt Real.pi)) * s ^ ((2 : ℝ) / 3)) := by
          field_simp [hsqrt2_ne]

/-- Verification of the WKB subleading hierarchy $S_1(s, 0) / S_0(s, 0) \to 0$ as
$s \to +\infty$ for every $n \ge 2$. -/
theorem tendsto_wkbActionOne_div_wkbActionZero_zero {n : ℕ} (hn : 2 ≤ n) :
    Tendsto (fun s : ℝ ↦ wkbActionOne n s 0 / wkbActionZero n s 0) atTop (𝓝 0) := by
  have hA : 0 < actionConst n := actionConst_pos hn
  have hexp_pos : 0 < ((n : ℝ) + 1) / (2 * (n : ℝ)) := by positivity
  have hden : Tendsto (fun s : ℝ ↦ wkbActionZero n s 0) atTop atTop := by
    have hpow : Tendsto (fun s : ℝ ↦ s ^ (((n : ℝ) + 1) / (2 * (n : ℝ)))) atTop atTop :=
      tendsto_rpow_atTop hexp_pos
    have hmul := Tendsto.const_mul_atTop hA hpow
    refine hmul.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    exact (wkbActionZero_zero hn hs).symm
  have hnum : Tendsto (fun s : ℝ ↦ wkbActionOne n s 0) atTop (𝓝 (Real.log (Real.sqrt 2))) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    exact (wkbActionOne_zero (by omega : 1 ≤ n) hs).symm
  exact hnum.div_atTop hden

end Papers.arxiv_2509_01252
