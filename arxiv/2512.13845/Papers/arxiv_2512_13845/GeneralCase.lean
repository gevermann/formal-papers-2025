module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lars T. Kyllingstad, "Co-simulation errors
   due to step size changes", arXiv:2512.13845 (v1), https://arxiv.org/abs/2512.13845. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_13845.Basic
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# General Coupled Co-Simulation Error Analysis

This module formalizes the general two-subsystem co-simulation error analysis of Section 3 of
`arXiv:2512.13845v1`, where subsystem $S_1$ integrates a zero-order hold (ZOH) extrapolation
$\tilde{u}_1(\tau) = q(t[n])$ of a coupling flow $q$ and subsystem $S_2$ integrates $q(\tau)$
directly.

## Main declarations

- `Papers.arxiv_2512_13845.zoh_flow_step` and `Papers.arxiv_2512_13845.zoh_flow_sum`:
  discrete step recurrence and accumulated sum
  $x_1[n] = x_1[0] + \sum_{i=0}^{n-1} q(t[i]) \Delta t[i]$.
- `Papers.arxiv_2512_13845.continuous_flow_step` and
  `Papers.arxiv_2512_13845.continuous_flow_sum`: discrete step recurrence and accumulated sum
  $x_2[n] = x_2[0] + \sum_{i=0}^{n-1} \int_{t[i]}^{t[i+1]} q(\tau)\,d\tau$.
- `Papers.arxiv_2512_13845.analytic_taylor_eq_tsum`: Taylor series expansion of a real-analytic
  coupling flow $q(\tau)$ centered at $t[i]$ on $[t[i], t[i+1]]$.
- `Papers.arxiv_2512_13845.analytic_intervalIntegral_eq_tsum`: term-by-term integration of the
  Taylor series of $q(\tau)$ over $[t[i], t[i+1]]$.
- `Papers.arxiv_2512_13845.general_discrepancy_full`: exact infinite-series representation of
  the state discrepancy $x_1[n] - x_2[n]$.
- `Papers.arxiv_2512_13845.general_discrepancy_simplified_bound`: quantitative $O(\Delta t^3)$
  error bound between $x_1[n] - x_2[n]$ and the leading-order step-size-change formula.
- `Papers.arxiv_2512_13845.general_discrepancy_isBigO`: asymptotic $O(h^3)$ remainder bound as
  $h \to 0$ under uniform grid scaling $t_h[i] = t_0 + h s[i]$.
- `Papers.arxiv_2512_13845.general_case_analytic_witness`: concrete non-constant real-analytic
  flow witness on a step-size-changing grid.

## Source correspondence

- General coupled flow setup ($u_1[n] = y_2[n] = q[n] = q(t[n])$, $\dot{x}_2 = q$,
  $\dot{x}_1 = \tilde{u}_1$, and accumulated expressions for $x_1[n]$):
  `paper.tex` lines 467–501 (Equations (27)–(31) and Figure 6).
- Real-analytic Taylor series on $[t[i], t[i+1]]$, term-by-term integration for $x_2[n]$, and
  full series discrepancy $\Delta x[n]$ (Equations (32)–(34)):
  `paper.tex` lines 511–544 (using the corrected Taylor centering
  at $t[i]$; see `README.md#formalization-notes`).
- Leading-order step-size-change discrepancy (Equations (35)–(37)):
  `paper.tex` lines 546–573.
-/

public section

open scoped BigOperators Asymptotics Topology
open MeasureTheory intervalIntegral

namespace Papers.arxiv_2512_13845

/-! ### Coupled flow setup for subsystems $S_1$ and $S_2$ -/

/-- One-step state recurrence $x_1[n+1] = x_1[n] + q(t[n]) \Delta t[n]$ for subsystem $S_1$
driven by the zero-order hold extrapolation $\tilde{u}_1(\tau) = q(t[n])$ on $(t[n], t[n+1]]$. -/
theorem zoh_flow_step {t : ℕ → ℝ} (ht : StrictMono t) (q : ℝ → ℝ) (x₁ : ℕ → ℝ)
    (x₁Cont : ℝ → ℝ) (hx₁_grid : ∀ k, x₁Cont (t k) = x₁ k)
    (hx₁_cont : ∀ n, ContinuousOn x₁Cont (Set.Icc (t n) (t (n + 1))))
    (hx₁_deriv : ∀ n, ∀ τ ∈ Set.Ioo (t n) (t (n + 1)),
      HasDerivAt x₁Cont (zoh t (fun k ↦ q (t k)) τ) τ)
    (n : ℕ) :
    x₁ (n + 1) = x₁ n + q (t n) * stepSize t n :=
  zoh_ode_step ht (fun k ↦ q (t k)) x₁ x₁Cont hx₁_grid hx₁_cont hx₁_deriv n

/-- Accumulated state trajectory $x_1[n] = x_1[0] + \sum_{i=0}^{n-1} q(t[i]) \Delta t[i]$ of
subsystem $S_1$ obtained by summing the ZOH step recurrence. -/
theorem zoh_flow_sum {t : ℕ → ℝ} (ht : StrictMono t) (q : ℝ → ℝ) (x₁ : ℕ → ℝ)
    (x₁Cont : ℝ → ℝ) (hx₁_grid : ∀ k, x₁Cont (t k) = x₁ k)
    (hx₁_cont : ∀ n, ContinuousOn x₁Cont (Set.Icc (t n) (t (n + 1))))
    (hx₁_deriv : ∀ n, ∀ τ ∈ Set.Ioo (t n) (t (n + 1)),
      HasDerivAt x₁Cont (zoh t (fun k ↦ q (t k)) τ) τ)
    (n : ℕ) :
    x₁ n = x₁ 0 + ∑ i ∈ Finset.range n, q (t i) * stepSize t i := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [zoh_flow_step ht q x₁ x₁Cont hx₁_grid hx₁_cont hx₁_deriv k, ih, Finset.sum_range_succ]
    ring

/-- One-step state recurrence $x_2[n+1] = x_2[n] + \int_{t[n]}^{t[n+1]} q(\tau)\,d\tau$ for
subsystem $S_2$ governed by $\dot{x}_2(\tau) = q(\tau)$. -/
theorem continuous_flow_step {t : ℕ → ℝ} (ht : StrictMono t) (q : ℝ → ℝ) (x₂ : ℕ → ℝ)
    (x₂Cont : ℝ → ℝ) (hx₂_grid : ∀ k, x₂Cont (t k) = x₂ k)
    (hx₂_cont : ∀ n, ContinuousOn x₂Cont (Set.Icc (t n) (t (n + 1))))
    (hx₂_deriv : ∀ n, ∀ τ ∈ Set.Ioo (t n) (t (n + 1)), HasDerivAt x₂Cont (q τ) τ)
    (hq_int : ∀ n, IntervalIntegrable q volume (t n) (t (n + 1)))
    (n : ℕ) :
    x₂ (n + 1) = x₂ n + ∫ τ in t n..t (n + 1), q τ := by
  have hle : t n ≤ t (n + 1) := ht.monotone (Nat.le_succ n)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hle (hx₂_cont n)
    (hx₂_deriv n) (hq_int n)
  rw [hx₂_grid (n + 1), hx₂_grid n] at hftc
  linarith

/-- Accumulated state trajectory
$x_2[n] = x_2[0] + \sum_{i=0}^{n-1} \int_{t[i]}^{t[i+1]} q(\tau)\,d\tau$ of subsystem $S_2$. -/
theorem continuous_flow_sum {t : ℕ → ℝ} (ht : StrictMono t) (q : ℝ → ℝ) (x₂ : ℕ → ℝ)
    (x₂Cont : ℝ → ℝ) (hx₂_grid : ∀ k, x₂Cont (t k) = x₂ k)
    (hx₂_cont : ∀ n, ContinuousOn x₂Cont (Set.Icc (t n) (t (n + 1))))
    (hx₂_deriv : ∀ n, ∀ τ ∈ Set.Ioo (t n) (t (n + 1)), HasDerivAt x₂Cont (q τ) τ)
    (hq_int : ∀ n, IntervalIntegrable q volume (t n) (t (n + 1)))
    (n : ℕ) :
    x₂ n = x₂ 0 + ∑ i ∈ Finset.range n, ∫ τ in t i..t (i + 1), q τ := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [continuous_flow_step ht q x₂ x₂Cont hx₂_grid hx₂_cont hx₂_deriv hq_int k, ih,
      Finset.sum_range_succ]
    ring

/-- Integral representation of the communication-point discrepancy $x_1[n] - x_2[n]$ between the
ZOH-driven subsystem $S_1$ and the continuous subsystem $S_2$. -/
theorem flow_discrepancy_integral (t : ℕ → ℝ) (q : ℝ → ℝ) (x₁ x₂ : ℕ → ℝ) (n : ℕ)
    (hx₁ : x₁ n = x₁ 0 + ∑ i ∈ Finset.range n, q (t i) * stepSize t i)
    (hx₂ : x₂ n = x₂ 0 + ∑ i ∈ Finset.range n, ∫ τ in t i..t (i + 1), q τ) :
    x₁ n - x₂ n =
      (x₁ 0 - x₂ 0) +
        ∑ i ∈ Finset.range n, (q (t i) * stepSize t i - ∫ τ in t i..t (i + 1), q τ) := by
  rw [hx₁, hx₂, add_sub_add_comm, ← Finset.sum_sub_distrib]

/-! ### Real-analytic Taylor series expansion on $[t[i], t[i+1]]$ -/

private lemma taylor_term_eq_powerSeries (q : ℝ → ℝ)
    (p : FormalMultilinearSeries ℝ ℝ ℝ) (c : ℝ) (r : ENNReal)
    (hf : HasFPowerSeriesOnBall q p c r) (k : ℕ) (τ : ℝ) :
    (1 / (k.factorial : ℝ)) * iteratedDeriv k q c * (τ - c) ^ k = p k (fun _ ↦ τ - c) := by
  have hfact : (k.factorial : ℝ) * p k (fun _ ↦ 1) = iteratedDeriv k q c := by
    have hsmul := hf.factorial_smul 1 k
    rw [nsmul_eq_mul, ← iteratedDeriv_eq_iteratedFDeriv] at hsmul
    exact hsmul
  have hp : p k (fun _ ↦ τ - c) = (τ - c) ^ k * p k (fun _ ↦ 1) := by
    have hfun : (fun _ : Fin k ↦ τ - c) = fun _ : Fin k ↦ (τ - c) • (1 : ℝ) := by
      ext _
      simp
    rw [hfun, ContinuousMultilinearMap.map_smul_univ]
    simp [smul_eq_mul]
  rw [hp, ← hfact]
  field_simp [Nat.factorial_ne_zero k]

private lemma sub_mem_eball_of_mem_Icc {t : ℕ → ℝ} {i : ℕ} {r : ENNReal}
    (hr : ENNReal.ofReal |stepSize t i| < r) {τ : ℝ} (hτ : τ ∈ Set.Icc (t i) (t (i + 1))) :
    τ - t i ∈ Metric.eball (0 : ℝ) r := by
  rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs]
  have habs : |τ - t i| ≤ |stepSize t i| := by
    rw [abs_of_nonneg (sub_nonneg.mpr hτ.1), stepSize_apply,
      abs_of_nonneg (sub_nonneg.mpr (hτ.1.trans hτ.2))]
    exact sub_le_sub_right hτ.2 (t i)
  exact lt_of_le_of_lt (ENNReal.ofReal_le_ofReal habs) hr

/-- Summability form of the Taylor series of a real-analytic coupling flow $q(\tau)$ centered at
$t[i]$ for $\tau \in [t[i], t[i+1]]$. -/
theorem analytic_taylor_hasSum (t : ℕ → ℝ) (q : ℝ → ℝ)
    (p : FormalMultilinearSeries ℝ ℝ ℝ) (r : ENNReal) (i : ℕ)
    (hf : HasFPowerSeriesOnBall q p (t i) r)
    (hr : ENNReal.ofReal |stepSize t i| < r)
    {τ : ℝ} (hτ : τ ∈ Set.Icc (t i) (t (i + 1))) :
    HasSum (fun k ↦ (1 / (k.factorial : ℝ)) * iteratedDeriv k q (t i) * (τ - t i) ^ k) (q τ) := by
  have hsum := hf.hasSum (sub_mem_eball_of_mem_Icc hr hτ)
  rw [add_sub_cancel] at hsum
  exact hsum.congr_fun fun k ↦ taylor_term_eq_powerSeries q p (t i) r hf k τ

/-- Pointwise Taylor series identity for a real-analytic coupling flow $q(\tau)$ on
$[t[i], t[i+1]]$, centered at $t[i]$. -/
theorem analytic_taylor_eq_tsum (t : ℕ → ℝ) (q : ℝ → ℝ)
    (p : FormalMultilinearSeries ℝ ℝ ℝ) (r : ENNReal) (i : ℕ)
    (hf : HasFPowerSeriesOnBall q p (t i) r)
    (hr : ENNReal.ofReal |stepSize t i| < r)
    {τ : ℝ} (hτ : τ ∈ Set.Icc (t i) (t (i + 1))) :
    q τ = ∑' k : ℕ, (1 / (k.factorial : ℝ)) * iteratedDeriv k q (t i) * (τ - t i) ^ k :=
  (analytic_taylor_hasSum t q p r i hf hr hτ).tsum_eq.symm

private lemma analytic_term_integral (t : ℕ → ℝ) (q : ℝ → ℝ) (i k : ℕ) :
    (∫ τ in t i..t (i + 1),
      (1 / (k.factorial : ℝ)) * iteratedDeriv k q (t i) * (τ - t i) ^ k) =
      (1 / ((k + 1).factorial : ℝ)) * iteratedDeriv k q (t i) * stepSize t i ^ (k + 1) := by
  have hmul :
      (fun τ : ℝ ↦ (1 / (k.factorial : ℝ)) * iteratedDeriv k q (t i) * (τ - t i) ^ k) =
        fun τ : ℝ ↦ ((1 / (k.factorial : ℝ)) * iteratedDeriv k q (t i)) * (τ - t i) ^ k := by
    ext τ
    ring
  rw [hmul, intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_right
    (fun u : ℝ ↦ u ^ k) (t i), integral_pow]
  simp only [sub_self, zero_pow (Nat.succ_ne_zero k), sub_zero]
  rw [← stepSize_apply, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  field_simp [Nat.factorial_ne_zero k, (by positivity : (k : ℝ) + 1 ≠ 0)]

/-- Term-by-term integration of the Taylor series of a real-analytic coupling flow $q(\tau)$ over
$[t[i], t[i+1]]$, yielding the series expansion of $x_2[i+1] - x_2[i]$. -/
theorem analytic_intervalIntegral_eq_tsum (t : ℕ → ℝ) (q : ℝ → ℝ)
    (p : FormalMultilinearSeries ℝ ℝ ℝ) (r : ENNReal) (i : ℕ)
    (hle : t i ≤ t (i + 1))
    (hf : HasFPowerSeriesOnBall q p (t i) r)
    (hr : ENNReal.ofReal |stepSize t i| < r) :
    (∫ τ in t i..t (i + 1), q τ) =
      ∑' k : ℕ,
        (1 / ((k + 1).factorial : ℝ)) * iteratedDeriv k q (t i) * stepSize t i ^ (k + 1) := by
  let μ : Measure ℝ := volume.restrict (Set.Ioc (t i) (t (i + 1)))
  let F : ℕ → ℝ → ℝ := fun k τ ↦
    (1 / (k.factorial : ℝ)) * iteratedDeriv k q (t i) * (τ - t i) ^ k
  let bound : ℕ → ℝ → ℝ := fun k _ ↦ ‖p k‖ * |stepSize t i| ^ k
  have hF_meas : ∀ k, AEStronglyMeasurable (F k) μ := by
    intro k
    have hcont : Continuous (F k) := by
      dsimp only [F]
      fun_prop
    exact hcont.aestronglyMeasurable
  have h_bound : ∀ k, ∀ᵐ τ ∂μ, ‖F k τ‖ ≤ bound k τ := by
    intro k
    refine (ae_restrict_mem measurableSet_Ioc).mono fun τ hτ ↦ ?_
    dsimp only [F, bound]
    rw [taylor_term_eq_powerSeries q p (t i) r hf k τ]
    have hle_op := ContinuousMultilinearMap.le_opNorm (p k) (fun _ : Fin k ↦ τ - t i)
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hle_op
    have habs : ‖τ - t i‖ ≤ |stepSize t i| := by
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hτ.1.le), stepSize_apply,
        abs_of_nonneg (sub_nonneg.mpr hle)]
      exact sub_le_sub_right hτ.2 (t i)
    exact hle_op.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) habs k)
      (norm_nonneg _))
  have hbound_sum : Summable (fun k ↦ ‖p k‖ * |stepSize t i| ^ k) := by
    simpa only [Real.coe_toNNReal _ (abs_nonneg _)] using
      p.summable_norm_mul_pow (lt_of_lt_of_le hr hf.r_le)
  have bound_summable : ∀ᵐ τ ∂μ, Summable (fun k ↦ bound k τ) :=
    Filter.Eventually.of_forall fun _ ↦ hbound_sum
  have bound_integrable : Integrable (fun τ ↦ ∑' k, bound k τ) μ := by
    have hfin : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (by simp)
    exact integrable_const (∑' k, bound k 0)
  have h_lim : ∀ᵐ τ ∂μ, HasSum (fun k ↦ F k τ) (q τ) := by
    refine (ae_restrict_mem measurableSet_Ioc).mono fun τ hτ ↦ ?_
    exact analytic_taylor_hasSum t q p r i hf hr ⟨hτ.1.le, hτ.2⟩
  have hdom := MeasureTheory.hasSum_integral_of_dominated_convergence
    bound hF_meas h_bound bound_summable bound_integrable h_lim
  have hcongr : (fun k ↦ ∫ τ, F k τ ∂μ) =
      fun k ↦ (1 / ((k + 1).factorial : ℝ)) * iteratedDeriv k q (t i) * stepSize t i ^ (k + 1) := by
    ext k
    dsimp only [μ]
    rw [← intervalIntegral.integral_of_le hle]
    exact analytic_term_integral t q i k
  rw [hcongr] at hdom
  rw [intervalIntegral.integral_of_le hle]
  exact hdom.tsum_eq.symm

/-- Exact infinite-series representation of the state discrepancy $x_1[n] - x_2[n]$ for a
real-analytic coupling flow $q$. -/
theorem general_discrepancy_full (t : ℕ → ℝ) (q : ℝ → ℝ) (x₁ x₂ : ℕ → ℝ) (n : ℕ)
    (hle : ∀ i < n, t i ≤ t (i + 1))
    (hanalytic : ∀ i < n, ∃ (p : FormalMultilinearSeries ℝ ℝ ℝ) (r : ENNReal),
      HasFPowerSeriesOnBall q p (t i) r ∧ ENNReal.ofReal |stepSize t i| < r)
    (hx₁ : x₁ n = x₁ 0 + ∑ i ∈ Finset.range n, q (t i) * stepSize t i)
    (hx₂ : x₂ n = x₂ 0 + ∑ i ∈ Finset.range n, ∫ τ in t i..t (i + 1), q τ) :
    x₁ n - x₂ n =
      (x₁ 0 - x₂ 0) -
        ∑ i ∈ Finset.range n,
          ∑' k : ℕ,
            (1 / ((k + 2).factorial : ℝ)) * iteratedDeriv (k + 1) q (t i) *
              stepSize t i ^ (k + 2) := by
  rw [flow_discrepancy_integral t q x₁ x₂ n hx₁ hx₂, sub_eq_add_neg]
  congr 1
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi' : i < n := Finset.mem_range.mp hi
  obtain ⟨p, r, hf, hr⟩ := hanalytic i hi'
  let term : ℕ → ℝ := fun k ↦
    (1 / ((k + 1).factorial : ℝ)) * iteratedDeriv k q (t i) * stepSize t i ^ (k + 1)
  have hsum_term : Summable term := by
    have h1 : Summable (fun k ↦ ‖p k‖ * |stepSize t i| ^ k * |stepSize t i|) := by
      simpa only [Real.coe_toNNReal _ (abs_nonneg _)] using
        (p.summable_norm_mul_pow (lt_of_lt_of_le hr hf.r_le)).mul_right |stepSize t i|
    refine Summable.of_norm_bounded h1 fun k ↦ ?_
    dsimp only [term]
    have hcoeff :
        ‖(1 / ((k + 1).factorial : ℝ)) * iteratedDeriv k q (t i) * stepSize t i ^ (k + 1)‖ ≤
          ‖(1 / (k.factorial : ℝ)) * iteratedDeriv k q (t i) * stepSize t i ^ k‖ *
            |stepSize t i| := by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul,
        pow_succ, abs_mul, abs_pow]
      have hfac_le : |1 / ((k + 1).factorial : ℝ)| ≤ |1 / (k.factorial : ℝ)| := by
        rw [abs_of_pos (by positivity), abs_of_pos (by positivity)]
        gcongr
        exact Nat.le_succ k
      have h0 : 0 ≤ |iteratedDeriv k q (t i)| * |stepSize t i| ^ k * |stepSize t i| := by
        positivity
      calc
        |1 / ((k + 1).factorial : ℝ)| * |iteratedDeriv k q (t i)| *
            (|stepSize t i| ^ k * |stepSize t i|) =
          |1 / ((k + 1).factorial : ℝ)| *
            (|iteratedDeriv k q (t i)| * |stepSize t i| ^ k * |stepSize t i|) := by ring
        _ ≤ |1 / (k.factorial : ℝ)| *
            (|iteratedDeriv k q (t i)| * |stepSize t i| ^ k * |stepSize t i|) :=
          mul_le_mul_of_nonneg_right hfac_le h0
        _ = |1 / (k.factorial : ℝ)| * |iteratedDeriv k q (t i)| * |stepSize t i| ^ k *
            |stepSize t i| := by ring
    refine hcoeff.trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
    have hpt := taylor_term_eq_powerSeries q p (t i) r hf k (t (i + 1))
    rw [← stepSize_apply] at hpt
    rw [hpt]
    have hle_op := ContinuousMultilinearMap.le_opNorm (p k) (fun _ : Fin k ↦ stepSize t i)
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Real.norm_eq_abs] at hle_op
    exact hle_op
  rw [analytic_intervalIntegral_eq_tsum t q p r i (hle i hi') hf hr]
  change q (t i) * stepSize t i - ∑' k : ℕ, term k = -∑' k : ℕ, term (k + 1)
  rw [hsum_term.tsum_eq_zero_add]
  have hzero : term 0 = q (t i) * stepSize t i := by
    simp [term]
  rw [hzero]
  ring

/-! ### Leading-order step-size-change discrepancy and remainder bounds -/

private lemma taylor_linear_remainder_bound {q : ℝ → ℝ} (hq : ContDiff ℝ 2 q)
    {a b M₂ : ℝ} (hbound : ∀ τ ∈ Set.uIcc a b, ‖iteratedDeriv 2 q τ‖ ≤ M₂)
    {x : ℝ} (hx : x ∈ Set.uIcc a b) :
    |q x - (q a + deriv q a * (x - a))| ≤ (1 / 2 : ℝ) * M₂ * (x - a) ^ 2 := by
  rcases eq_or_ne a x with rfl | hax
  · simp
  · have huIcc : Set.uIcc a x ⊆ Set.uIcc a b := Set.uIcc_subset_uIcc_left hx
    obtain ⟨ξ, hξ, hrem⟩ :=
      taylor_mean_remainder_lagrange_iteratedDeriv (f := q) (n := 1) hax
        (hq.contDiffOn.of_le le_rfl)
    have htaylor :
        taylorWithinEval q 1 (Set.uIcc a x) a x = q a + deriv q a * (x - a) := by
      have hud : UniqueDiffOn ℝ (Set.uIcc a x) := uniqueDiffOn_uIcc hax
      have hdiff : DifferentiableAt ℝ q a :=
        (hq.contDiffAt (n := 2)).differentiableAt (by norm_num)
      simp only [taylorWithinEval_succ, taylor_within_zero_eval, Nat.factorial_zero,
        Nat.cast_one, mul_one, smul_eq_mul]
      rw [iteratedDerivWithin_one, hdiff.derivWithin (hud a (Set.left_mem_uIcc))]
      ring
    rw [htaylor] at hrem
    rw [hrem, abs_div, abs_mul, Nat.abs_cast]
    have hξ_mem : ξ ∈ Set.uIcc a b := huIcc (Set.Ioo_subset_Icc_self hξ)
    have hξ_bound : |iteratedDeriv 2 q ξ| ≤ M₂ := by
      simpa [Real.norm_eq_abs] using hbound ξ hξ_mem
    have hsq : |(x - a) ^ (1 + 1)| = (x - a) ^ 2 := by
      rw [one_add_one_eq_two, abs_pow, sq_abs]
    rw [hsq]
    have hfac : (((1 + 1).factorial : ℝ)) = 2 := by norm_num
    rw [hfac]
    calc
      |iteratedDeriv 2 q ξ| * (x - a) ^ 2 / 2 ≤ M₂ * (x - a) ^ 2 / 2 := by gcongr
      _ = (1 / 2 : ℝ) * M₂ * (x - a) ^ 2 := by ring

private lemma intervalIntegral_sq_sub_abs (a b : ℝ) :
    (∫ τ in a..b, (τ - a) ^ 2) = (b - a) ^ 3 / 3 := by
  rw [intervalIntegral.integral_comp_sub_right (fun u : ℝ ↦ u ^ 2) a, integral_pow]
  norm_num

/-- Single-step error bound between the exact ZOH discrepancy on `[a, b]` and its leading-order
trapezoidal/step-size-change approximation `-(1 / 2) * (q b - q a) * (b - a)`. -/
theorem single_step_discrepancy_bound {q : ℝ → ℝ} (hq : ContDiff ℝ 2 q)
    {a b M₂ : ℝ} (hbound : ∀ τ ∈ Set.uIcc a b, ‖iteratedDeriv 2 q τ‖ ≤ M₂) :
    |(q a * (b - a) - ∫ τ in a..b, q τ) - (-(1 / 2 : ℝ) * (q b - q a) * (b - a))| ≤
      (5 / 12 : ℝ) * M₂ * |b - a| ^ 3 := by
  have hint_q : IntervalIntegrable q volume a b := hq.continuous.intervalIntegrable a b
  have hint_lin : IntervalIntegrable (fun τ : ℝ ↦ q a + deriv q a * (τ - a)) volume a b := by
    have hcont : Continuous (fun τ : ℝ ↦ q a + deriv q a * (τ - a)) := by fun_prop
    exact hcont.intervalIntegrable a b
  have hint_lin_val :
      (∫ τ in a..b, (q a + deriv q a * (τ - a))) =
        q a * (b - a) + (1 / 2 : ℝ) * deriv q a * (b - a) ^ 2 := by
    rw [intervalIntegral.integral_add intervalIntegrable_const
      ((by fun_prop : Continuous (fun τ : ℝ ↦ deriv q a * (τ - a))).intervalIntegrable a b),
      intervalIntegral.integral_const, smul_eq_mul, mul_comm,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_right (fun u : ℝ ↦ u) a, integral_id]
    norm_num
    ring
  have hdecomp :
      (q a * (b - a) - ∫ τ in a..b, q τ) - (-(1 / 2 : ℝ) * (q b - q a) * (b - a)) =
        (1 / 2 : ℝ) * (q b - (q a + deriv q a * (b - a))) * (b - a) -
          ∫ τ in a..b, (q τ - (q a + deriv q a * (τ - a))) := by
    rw [intervalIntegral.integral_sub hint_q hint_lin, hint_lin_val]
    ring
  have hterm1 :
      |(1 / 2 : ℝ) * (q b - (q a + deriv q a * (b - a))) * (b - a)| ≤
        (1 / 4 : ℝ) * M₂ * |b - a| ^ 3 := by
    rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2)]
    have hb := taylor_linear_remainder_bound hq hbound Set.right_mem_uIcc
    rw [← sq_abs] at hb
    calc
      (1 / 2 : ℝ) * |q b - (q a + deriv q a * (b - a))| * |b - a| ≤
        (1 / 2 : ℝ) * ((1 / 2 : ℝ) * M₂ * |b - a| ^ 2) * |b - a| := by gcongr
      _ = (1 / 4 : ℝ) * M₂ * |b - a| ^ 3 := by ring
  have hterm2 :
      |∫ τ in a..b, (q τ - (q a + deriv q a * (τ - a)))| ≤
        (1 / 6 : ℝ) * M₂ * |b - a| ^ 3 := by
    have hbound_int :
        ∀ τ ∈ Set.uIcc a b,
          ‖q τ - (q a + deriv q a * (τ - a))‖ ≤ (1 / 2 : ℝ) * M₂ * (τ - a) ^ 2 := by
      intro τ hτ
      rw [Real.norm_eq_abs]
      exact taylor_linear_remainder_bound hq hbound hτ
    have hint_majorant :
        IntervalIntegrable (fun τ : ℝ ↦ (1 / 2 : ℝ) * M₂ * (τ - a) ^ 2) volume a b := by
      have hcont : Continuous (fun τ : ℝ ↦ (1 / 2 : ℝ) * M₂ * (τ - a) ^ 2) := by fun_prop
      exact hcont.intervalIntegrable a b
    rcases le_total a b with hab | hba
    · have hnorm_le :=
        intervalIntegral.norm_integral_le_of_norm_le hab
          (Filter.Eventually.of_forall fun τ hτ ↦
            hbound_int τ (Set.uIcc_of_le hab ▸ Set.Ioc_subset_Icc_self hτ)) hint_majorant
      rw [Real.norm_eq_abs, intervalIntegral.integral_const_mul, intervalIntegral_sq_sub_abs]
        at hnorm_le
      rw [abs_of_nonneg (sub_nonneg.mpr hab)]
      linarith
    · rw [intervalIntegral.integral_symm, abs_neg]
      have hnorm_le :=
        intervalIntegral.norm_integral_le_of_norm_le hba
          (Filter.Eventually.of_forall fun τ hτ ↦
            hbound_int τ (Set.uIcc_of_ge hba ▸ Set.Ioc_subset_Icc_self hτ)) hint_majorant.symm
      rw [Real.norm_eq_abs, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_sub_right (fun u : ℝ ↦ u ^ 2) a, integral_pow] at hnorm_le
      norm_num at hnorm_le
      rw [abs_of_nonpos (sub_nonpos.mpr hba)]
      linarith
  rw [hdecomp]
  calc
    |(1 / 2 : ℝ) * (q b - (q a + deriv q a * (b - a))) * (b - a) -
        ∫ τ in a..b, (q τ - (q a + deriv q a * (τ - a)))| ≤
      |(1 / 2 : ℝ) * (q b - (q a + deriv q a * (b - a))) * (b - a)| +
        |∫ τ in a..b, (q τ - (q a + deriv q a * (τ - a)))| := abs_sub _ _
    _ ≤ (1 / 4 : ℝ) * M₂ * |b - a| ^ 3 + (1 / 6 : ℝ) * M₂ * |b - a| ^ 3 := add_le_add hterm1 hterm2
    _ = (5 / 12 : ℝ) * M₂ * |b - a| ^ 3 := by ring

/-- Quantitative remainder bound for the leading-order step-size-change discrepancy formula
(Equation (37)): when $x_1[0] = x_2[0]$ and $n \ge 1$, the error between $x_1[n] - x_2[n]$ and
the leading-order step-size-change expression is bounded by
$\frac{5}{12} M_2 \sum_{i=0}^{n-1} \Delta t[i]^3$. -/
theorem general_discrepancy_simplified_bound (t : ℕ → ℝ) (q : ℝ → ℝ) (x₁ x₂ : ℕ → ℝ)
    {M₂ : ℝ} (hq : ContDiff ℝ 2 q)
    (hbound : ∀ τ, ‖iteratedDeriv 2 q τ‖ ≤ M₂)
    (ht : StrictMono t) (hx₀ : x₁ 0 = x₂ 0) {n : ℕ} (hn : 1 ≤ n)
    (hx₁ : x₁ n = x₁ 0 + ∑ i ∈ Finset.range n, q (t i) * stepSize t i)
    (hx₂ : x₂ n = x₂ 0 + ∑ i ∈ Finset.range n, ∫ τ in t i..t (i + 1), q τ) :
    |(x₁ n - x₂ n) -
        ((1 / 2 : ℝ) * q (t 0) * stepSize t 0 +
          (1 / 2 : ℝ) * ∑ i ∈ Finset.Ico 1 n, q (t i) * (stepSize t i - stepSize t (i - 1)) -
          (1 / 2 : ℝ) * q (t n) * stepSize t (n - 1))| ≤
      (5 / 12 : ℝ) * M₂ * ∑ i ∈ Finset.range n, stepSize t i ^ 3 := by
  have hab := abel_sum_discrepancy (fun i ↦ q (t i)) (stepSize t) hn
  have hdisc := flow_discrepancy_integral t q x₁ x₂ n hx₁ hx₂
  rw [hx₀, sub_self, zero_add] at hdisc
  rw [hdisc, ← hab, sub_eq_add_neg, neg_mul, neg_neg, Finset.mul_sum, ← Finset.sum_add_distrib]
  calc
    |∑ i ∈ Finset.range n,
        ((q (t i) * stepSize t i - ∫ τ in t i..t (i + 1), q τ) +
          (1 / 2 : ℝ) * ((q (t (i + 1)) - q (t i)) * stepSize t i))| ≤
      ∑ i ∈ Finset.range n,
        |(q (t i) * stepSize t i - ∫ τ in t i..t (i + 1), q τ) +
          (1 / 2 : ℝ) * ((q (t (i + 1)) - q (t i)) * stepSize t i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range n, (5 / 12 : ℝ) * M₂ * stepSize t i ^ 3 := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hstep := single_step_discrepancy_bound hq (fun τ _ ↦ hbound τ)
        (a := t i) (b := t (i + 1))
      rw [← stepSize_apply, abs_of_pos (stepSize_pos_of_strictMono ht i)] at hstep
      convert hstep using 2
      ring
    _ = (5 / 12 : ℝ) * M₂ * ∑ i ∈ Finset.range n, stepSize t i ^ 3 := by
      rw [Finset.mul_sum]

/-- Asymptotic $O(h^3)$ remainder bound as $h \to 0$ for the leading-order step-size-change
discrepancy formula on uniformly scaled grids $t_h[i] = t_0 + h s[i]$. -/
theorem general_discrepancy_isBigO (t₀ : ℝ) (s : ℕ → ℝ) (q : ℝ → ℝ)
    (hq : ContDiff ℝ 2 q) {n : ℕ} (hn : 1 ≤ n) :
    (fun h : ℝ ↦
      let t_h := fun i : ℕ ↦ t₀ + h * s i
      (∑ i ∈ Finset.range n, (q (t_h i) * stepSize t_h i - ∫ τ in t_h i..t_h (i + 1), q τ)) -
        ((1 / 2 : ℝ) * q (t_h 0) * stepSize t_h 0 +
          (1 / 2 : ℝ) * ∑ i ∈ Finset.Ico 1 n,
            q (t_h i) * (stepSize t_h i - stepSize t_h (i - 1)) -
          (1 / 2 : ℝ) * q (t_h n) * stepSize t_h (n - 1))) =O[𝓝 (0 : ℝ)]
      fun h : ℝ ↦ h ^ 3 := by
  let R : ℝ := ∑ i ∈ Finset.range (n + 1), |s i|
  have hR_nonneg : 0 ≤ R := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hcont2 : Continuous (fun τ ↦ ‖iteratedDeriv 2 q τ‖) :=
    (hq.continuous_iteratedDeriv 2 le_rfl).norm
  obtain ⟨M₂, hM₂_bound⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (t₀ - R) (t₀ + R)) hcont2.continuousOn
  let M₂' : ℝ := max M₂ 0
  let C : ℝ := (5 / 12 : ℝ) * M₂' * ∑ i ∈ Finset.range n, |stepSize s i| ^ 3
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with h hh
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
  let t_h : ℕ → ℝ := fun i ↦ t₀ + h * s i
  have ht_mem : ∀ k ≤ n, t_h k ∈ Set.Icc (t₀ - R) (t₀ + R) := by
    intro k hk
    have hsk_le : |s k| ≤ R :=
      Finset.single_le_sum (fun i _ ↦ abs_nonneg (s i))
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
    have hmul : |h * s k| ≤ R := by
      rw [abs_mul]
      calc
        |h| * |s k| ≤ 1 * |s k| := mul_le_mul_of_nonneg_right hh.le (abs_nonneg _)
        _ = |s k| := one_mul _
        _ ≤ R := hsk_le
    rw [abs_le] at hmul
    constructor <;> dsimp only [t_h] <;> linarith
  have hab := abel_sum_discrepancy (fun i ↦ q (t_h i)) (stepSize t_h) hn
  dsimp only
  rw [Real.norm_eq_abs, ← hab, sub_eq_add_neg, neg_mul, neg_neg, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  have hsum_bound :
      |∑ i ∈ Finset.range n,
          ((q (t_h i) * stepSize t_h i - ∫ τ in t_h i..t_h (i + 1), q τ) +
            (1 / 2 : ℝ) * ((q (t_h (i + 1)) - q (t_h i)) * stepSize t_h i))| ≤
        ∑ i ∈ Finset.range n, (5 / 12 : ℝ) * M₂' * |stepSize t_h i| ^ 3 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
    have hi' : i < n := Finset.mem_range.mp hi
    have huIcc : Set.uIcc (t_h i) (t_h (i + 1)) ⊆ Set.Icc (t₀ - R) (t₀ + R) :=
      Set.uIcc_subset_Icc (ht_mem i hi'.le) (ht_mem (i + 1) hi')
    have hbound_step : ∀ τ ∈ Set.uIcc (t_h i) (t_h (i + 1)), ‖iteratedDeriv 2 q τ‖ ≤ M₂' := by
      intro τ hτ
      have hτ_norm := hM₂_bound τ (huIcc hτ)
      rw [Real.norm_of_nonneg (norm_nonneg _)] at hτ_norm
      exact hτ_norm.trans (le_max_left M₂ 0)
    have hstep := single_step_discrepancy_bound hq hbound_step
      (a := t_h i) (b := t_h (i + 1))
    rw [← stepSize_apply] at hstep
    convert hstep using 2
    ring
  have hstep_scale : ∀ i : ℕ, |stepSize t_h i| ^ 3 = |stepSize s i| ^ 3 * |h| ^ 3 := by
    intro i
    have hdiff : stepSize t_h i = h * stepSize s i := by
      simp only [stepSize_apply, t_h]
      ring
    rw [hdiff, abs_mul, mul_pow, mul_comm]
  refine hsum_bound.trans_eq ?_
  simp_rw [hstep_scale, ← mul_assoc]
  rw [← Finset.sum_mul, Real.norm_eq_abs, abs_pow]
  dsimp only [C]
  rw [Finset.mul_sum]

/-! ### Intended-domain real-analytic witness -/

/-- Non-constant real-analytic coupling flow witness (`q = Real.exp`) on a single-step-change
communication grid `twoStepGrid 0 0.1 0.2 2`, verifying global power-series convergence at every
communication point and a strictly positive leading-order step-size-change contribution at the
step-size transition index `K = 2`. -/
theorem general_case_analytic_witness :
    let t := twoStepGrid 0 0.1 0.2 2
    let q : ℝ → ℝ := Real.exp
    StrictMono t ∧
      q (t 1) ≠ q (t 0) ∧
      (∀ i : ℕ, ∃ (p : FormalMultilinearSeries ℝ ℝ ℝ) (r : ENNReal),
        HasFPowerSeriesOnBall q p (t i) r ∧ ENNReal.ofReal |stepSize t i| < r) ∧
      0 < (1 / 2 : ℝ) * q (t 2) * (stepSize t 2 - stepSize t 1) := by
  dsimp only
  refine ⟨twoStepGrid_strictMono (by norm_num) (by norm_num) 0 2, ?_, ?_, ?_⟩
  · have ht0 : twoStepGrid 0 0.1 0.2 2 0 = 0 := twoStepGrid_zero 0 0.1 0.2 2
    have ht1 : twoStepGrid 0 0.1 0.2 2 1 = 0.1 := by
      have hstep := twoStepGrid_stepSize_lt 0 0.1 0.2 (K := 2) (i := 0) (by norm_num)
      rw [stepSize_apply, ht0] at hstep
      linarith
    rw [ht0, ht1, Real.exp_zero]
    exact ne_of_gt (Real.one_lt_exp_iff.mpr (by norm_num))
  · intro i
    let r₀ : NNReal := ⟨|stepSize (twoStepGrid 0 0.1 0.2 2) i| + 1, by positivity⟩
    refine ⟨Real.exp (twoStepGrid 0 0.1 0.2 2 i) • NormedSpace.expSeries ℝ ℝ, r₀, ?_, ?_⟩
    · have hexp0 : HasFPowerSeriesOnBall Real.exp (NormedSpace.expSeries ℝ ℝ) 0 ⊤ := by
        rw [Real.exp_eq_exp_ℝ]
        exact NormedSpace.exp_hasFPowerSeriesOnBall
      have hsum_norm :
          Summable (fun n ↦
            ‖(Real.exp (twoStepGrid 0 0.1 0.2 2 i) • NormedSpace.expSeries ℝ ℝ) n‖ *
              (r₀ : ℝ) ^ n) := by
        have h0 := (NormedSpace.expSeries ℝ ℝ).summable_norm_mul_pow
          (r := r₀) (lt_of_lt_of_le (by simp : (r₀ : ENNReal) < ⊤) hexp0.r_le)
        simpa [norm_smul, mul_assoc] using h0.mul_left ‖Real.exp (twoStepGrid 0 0.1 0.2 2 i)‖
      have hpos : (0 : ENNReal) < r₀ := ENNReal.coe_pos.mpr
        (lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_left (abs_nonneg _)))
      refine ⟨FormalMultilinearSeries.le_radius_of_summable _ hsum_norm, hpos, fun {y} _ ↦ ?_⟩
      have hshift :
          (fun n ↦ (Real.exp (twoStepGrid 0 0.1 0.2 2 i) • NormedSpace.expSeries ℝ ℝ) n
            (fun _ ↦ y)) =
            fun n ↦ Real.exp (twoStepGrid 0 0.1 0.2 2 i) *
              NormedSpace.expSeries ℝ ℝ n (fun _ ↦ y) := by
        ext n
        simp [smul_eq_mul]
      rw [hshift, Real.exp_add]
      have hsum0 := (hexp0.hasSum (y := y) (by simp)).mul_left
        (Real.exp (twoStepGrid 0 0.1 0.2 2 i))
      rw [zero_add] at hsum0
      exact hsum0
    · rw [← ENNReal.ofReal_coe_nnreal]
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (abs_nonneg _)).mpr (lt_add_one _)
  · have hstep1 : stepSize (twoStepGrid 0 0.1 0.2 2) 1 = 0.1 :=
      twoStepGrid_stepSize_lt 0 0.1 0.2 (K := 2) (i := 1) (by norm_num)
    have hstep2 : stepSize (twoStepGrid 0 0.1 0.2 2) 2 = 0.2 :=
      twoStepGrid_stepSize_ge 0 0.1 0.2 (K := 2) (i := 2) le_rfl
    rw [hstep1, hstep2]
    have hexp_pos : 0 < Real.exp (twoStepGrid 0 0.1 0.2 2 2) := Real.exp_pos _
    linarith

end Papers.arxiv_2512_13845
