module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ansh Nagda, Prasad Raghavendra, "On optimal
   distinguishers for Planted Clique", arXiv:2505.01990, https://arxiv.org/abs/2505.01990.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_01990.Reduction
public import CslibFrontier.MachineLearning.LossMinimization.StochasticGradientDescent
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.PiL2
import CslibFrontier.Foundations.Analysis.Calculus.LipschitzDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Compactness.Compact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Smooth ReLU Approximations, Rejection Tilting, and SGD Convergence

Formalizes smooth ReLU approximations, rejection-conditioned distributions (`t1.tex:35-48`), and
stochastic gradient descent convergence (`a1.tex:13-42`) for Ansh Nagda and Prasad Raghavendra,
*On optimal distinguishers for Planted Clique* (`arXiv:2505.01990`), unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `SmoothReLU`: smooth convex approximation to $t \mapsto \max(0, t)$ (`t1.tex:42-48`).
* `logisticSmooth`: logistic smoothing $\sigma(t) = \frac{\delta}{\ln 2} \ln(1 + 2^{t/\delta})$
  from `t1.tex:42`.
* `quadSmooth`: piecewise-quadratic Huber–ReLU smoothing with exact rational piecewise-linear
  derivative $\mathrm{clamp}_{[0,1]}((t + \delta)/(2\delta))$, used for fixed-point PPT SGD.
* `tiltPMF`: rejection-conditioned distribution $dP^*(x) = dP(x) \cdot p(x) / \mathbb{E}_P[p]$
  (`t1.tex:35-37`).

## Main results

* `smooth_convex_grad_norm_sq_le`: Garrigos–Gower Lemma 2.28 (`a1.tex:40-42`) derived from
  `norm_sq_le_of_lipschitzWith_hasFDerivAt`.
* `sgd_convergence_measure`, `sgd_convergence_finite`: stochastic gradient descent convergence
  (`thm:sgd`, `a1.tex:13-19`), recalling `Cslib.MachineLearning.integral_trueRisk_sgd_average_le`
  with an explicit starting-distance radius $B \ge \|x_0 - \hat{x}\|_2$.
* `claim_optim_bound`: coercive lower bound $\mathbb{E}_P[\sigma(1 + g)] \ge 1 - 4 c \varepsilon_1
  + \varepsilon_1 \|g\|_{2, N}$ (`claim:optim-bound`, `t1.tex:67-69`, `103-133`).
* `claim_sgd`: high-probability small-gradient guarantee for rounded SGD iterates
  (`claim:sgd`, `t1.tex:59-63`, `a1.tex`).
* `general_2_hardcore`: `thm:general-2` (`t1.tex:6-20`), yielding $P^*$ with
  $\|dP^*/dP\|_\infty \le 1 + 14 c R^{(P,N)}[V]$, acceptance rate $\mathbb{E}_P[p] \ge 3/8$,
  and $R^{(P^*, N)}[V] \le \delta$.
* `general_2_exact_zero_moment_match`: compactness remark (`t1.tex:28`), establishing existence of
  $P^*$ with $\|dP^*/dP\|_\infty \le 1 + 14 c R^{(P,N)}[V]$ and $R^{(P^*, N)}[V] = 0$.
-/

public section

namespace Papers.arxiv_2505_01990

open Finset Cslib.Probability
open scoped BigOperators ENNReal Cslib.Probability.PMF RealInnerProductSpace

/-! ### Smooth Approximations to $\max(0, t)$ (`t1.tex:42-48`) -/

section SmoothReLUs

/-- Smooth convex approximation $\sigma : \mathbb{R} \to \mathbb{R}$ to $t \mapsto \max(0, t)$
satisfying the four properties of `t1.tex:43-48` with smoothness constant `L`. -/
structure SmoothReLU (δ L : ℝ) where
  /-- Function value $\sigma(t)$. -/
  fn : ℝ → ℝ
  /-- Derivative $\sigma'(t)$. -/
  deriv : ℝ → ℝ
  /-- Exact differentiability everywhere. -/
  hasDeriv : ∀ t, HasDerivAt fn (deriv t) t
  /-- Nonnegativity of derivative: $\sigma'(t) \ge 0$. -/
  deriv_nonneg : ∀ t, 0 ≤ deriv t
  /-- Upper bound on derivative: $\sigma'(t) \le 1$. -/
  deriv_le_one : ∀ t, deriv t ≤ 1
  /-- Monotonicity of derivative (convexity of $\sigma$). -/
  deriv_mono : Monotone deriv
  /-- Lower bound $\sigma(t) \ge \max(0, t)$. -/
  ge_max : ∀ t, max 0 t ≤ fn t
  /-- Value at zero $\sigma(0) \le \delta$. -/
  at_zero_le : fn 0 ≤ δ
  /-- $L$-Lipschitz continuity of $\sigma'$ ($|\sigma''| \le L$). -/
  deriv_lipschitz : ∀ s t, |deriv s - deriv t| ≤ L * |s - t|

/-- First-order convexity inequality for `SmoothReLU`:
$\sigma(y) \ge \sigma(x) + \sigma'(x)(y - x)$. -/
theorem SmoothReLU.sub_ge_deriv_mul {δ L : ℝ} (σ : SmoothReLU δ L) (x y : ℝ) :
    σ.fn x + σ.deriv x * (y - x) ≤ σ.fn y := by
  rcases le_total x y with hxy | hyx
  · rcases eq_or_lt_of_le hxy with rfl | hlt
    · simp
    · obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope σ.fn σ.deriv hlt
        (fun t _ ↦ (σ.hasDeriv t).continuousAt.continuousWithinAt)
        (fun t _ ↦ σ.hasDeriv t)
      have hmono : σ.deriv x ≤ σ.deriv c := σ.deriv_mono hc.1.le
      have hsub : 0 < y - x := sub_pos.mpr hlt
      have hmul : σ.deriv x * (y - x) ≤ σ.deriv c * (y - x) :=
        mul_le_mul_of_nonneg_right hmono hsub.le
      have hmv' : σ.deriv c * (y - x) = σ.fn y - σ.fn x := by
        rw [hmv, div_mul_cancel₀ _ hsub.ne']
      linarith
  · rcases eq_or_lt_of_le hyx with rfl | hlt
    · simp
    · obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope σ.fn σ.deriv hlt
        (fun t _ ↦ (σ.hasDeriv t).continuousAt.continuousWithinAt)
        (fun t _ ↦ σ.hasDeriv t)
      have hmono : σ.deriv c ≤ σ.deriv x := σ.deriv_mono hc.2.le
      have hsub : 0 < x - y := sub_pos.mpr hlt
      have hmul : σ.deriv c * (x - y) ≤ σ.deriv x * (x - y) :=
        mul_le_mul_of_nonneg_right hmono hsub.le
      have hmv' : σ.deriv c * (x - y) = σ.fn x - σ.fn y := by
        rw [hmv, div_mul_cancel₀ _ hsub.ne']
      linarith

/-- Convexity inequality at $0$: $\sigma(t) - \sigma(0) \le t \cdot \sigma'(t)$ (`t1.tex:79`). -/
theorem SmoothReLU.sub_zero_le_mul_deriv {δ L : ℝ} (σ : SmoothReLU δ L) (t : ℝ) :
    σ.fn t - σ.fn 0 ≤ t * σ.deriv t := by
  have h := σ.sub_ge_deriv_mul t 0
  linarith

/-- Upper bound $\sigma(1) \le \delta + 1$. -/
theorem SmoothReLU.at_one_le {δ L : ℝ} (σ : SmoothReLU δ L) : σ.fn 1 ≤ δ + 1 := by
  have h := σ.sub_zero_le_mul_deriv 1
  have h1 := σ.deriv_le_one 1
  have h0 := σ.at_zero_le
  linarith

/-- Exact logistic smoothing $\sigma(t) = \frac{\delta}{\ln 2} \ln(1 + 2^{t/\delta})$ from
`t1.tex:42`. -/
@[expose] noncomputable def logisticSmooth {δ : ℝ} (hδ : 0 < δ) : SmoothReLU δ (1 / δ) where
  fn t := (δ / Real.log 2) * Real.log (1 + Real.exp (t * Real.log 2 / δ))
  deriv t := 1 / (1 + Real.exp (-t * Real.log 2 / δ))
  hasDeriv t := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hpos : 0 < 1 + Real.exp (t * Real.log 2 / δ) := by positivity
    have h1 : HasDerivAt (fun s ↦ s * Real.log 2 / δ) (Real.log 2 / δ) t := by
      have := (hasDerivAt_id t).mul_const (Real.log 2)
      simpa using this.div_const δ
    have h2 : HasDerivAt (fun s ↦ 1 + Real.exp (s * Real.log 2 / δ))
        (Real.exp (t * Real.log 2 / δ) * (Real.log 2 / δ)) t := by
      simpa using (Real.hasDerivAt_exp _).comp t h1 |>.const_add 1
    have h3 : HasDerivAt (fun s ↦ Real.log (1 + Real.exp (s * Real.log 2 / δ)))
        (Real.exp (t * Real.log 2 / δ) * (Real.log 2 / δ) /
          (1 + Real.exp (t * Real.log 2 / δ))) t := h2.log hpos.ne'
    have h4 := h3.const_mul (δ / Real.log 2)
    convert h4 using 1
    have hexp_pos : 0 < Real.exp (t * Real.log 2 / δ) := Real.exp_pos _
    have hexp_neg : Real.exp (-t * Real.log 2 / δ) = (Real.exp (t * Real.log 2 / δ))⁻¹ := by
      rw [← Real.exp_neg]; congr 1; ring
    rw [hexp_neg]
    have hden : 1 + (Real.exp (t * Real.log 2 / δ))⁻¹ ≠ 0 := by positivity
    field_simp [hlog2.ne', hδ.ne', hpos.ne', hexp_pos.ne', hden]
    ring
  deriv_nonneg t := by positivity
  deriv_le_one t := by
    rw [div_le_one (by positivity)]
    linarith [Real.exp_pos (-t * Real.log 2 / δ)]
  deriv_mono := by
    intro s t hst
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hexp : Real.exp (-t * Real.log 2 / δ) ≤ Real.exp (-s * Real.log 2 / δ) := by
      apply Real.exp_le_exp.mpr
      have : -t * Real.log 2 ≤ -s * Real.log 2 := by nlinarith
      exact div_le_div_of_nonneg_right this hδ.le
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  ge_max t := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    refine max_le ?_ ?_
    · refine mul_nonneg (div_nonneg hδ.le hlog2.le) ?_
      exact Real.log_nonneg (by linarith [Real.exp_pos (t * Real.log 2 / δ)])
    · have hlt : Real.exp (t * Real.log 2 / δ) ≤ 1 + Real.exp (t * Real.log 2 / δ) := by linarith
      have hlog : t * Real.log 2 / δ ≤ Real.log (1 + Real.exp (t * Real.log 2 / δ)) := by
        conv_lhs => rw [← Real.log_exp (t * Real.log 2 / δ)]
        exact Real.log_le_log (Real.exp_pos _) hlt
      have hmul := mul_le_mul_of_nonneg_left hlog (div_nonneg hδ.le hlog2.le)
      have hcancel : (δ / Real.log 2) * (t * Real.log 2 / δ) = t := by
        field_simp [hδ.ne', hlog2.ne']
      linarith
  at_zero_le := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    simp only [zero_mul, zero_div, Real.exp_zero]
    have h1 : (1 : ℝ) + 1 = 2 := by norm_num
    rw [h1, div_mul_cancel₀ _ hlog2.ne']
  deriv_lipschitz s t := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog2_le : Real.log 2 ≤ 1 := by
      have h2e : (2 : ℝ) ≤ Real.exp 1 := by
        have := Real.add_one_le_exp (1 : ℝ)
        linarith
      simpa [Real.log_exp] using Real.log_le_log (by norm_num) h2e
    let g : ℝ → ℝ := fun x ↦ 1 / (1 + Real.exp (-x * Real.log 2 / δ))
    let g' : ℝ → ℝ := fun x ↦
      (Real.log 2 / δ) * Real.exp (-x * Real.log 2 / δ) /
        (1 + Real.exp (-x * Real.log 2 / δ)) ^ 2
    have hgderiv (x : ℝ) : HasDerivAt g (g' x) x := by
      have h1 : HasDerivAt (fun u ↦ -u * Real.log 2 / δ) (-(Real.log 2 / δ)) x := by
        have := ((hasDerivAt_id x).neg.mul_const (Real.log 2)).div_const δ
        convert this using 1
        · funext u; simp
        · ring
      have h2 : HasDerivAt (fun u ↦ 1 + Real.exp (-u * Real.log 2 / δ))
          (Real.exp (-x * Real.log 2 / δ) * -(Real.log 2 / δ)) x := by
        simpa using ((Real.hasDerivAt_exp _).comp x h1).const_add 1
      have h3 := (hasDerivAt_const x (1 : ℝ)).div h2 (by positivity)
      convert h3 using 1
      dsimp only [g']; ring
    have hg'_bound (x : ℝ) : |g' x| ≤ 1 / δ := by
      set e := Real.exp (-x * Real.log 2 / δ)
      have he : 0 < e := Real.exp_pos _
      have hnn : 0 ≤ g' x := by dsimp only [g']; positivity
      rw [abs_of_nonneg hnn]
      have h4e : 4 * e ≤ (1 + e) ^ 2 := by nlinarith [sq_nonneg (1 - e)]
      have hrat : e / (1 + e) ^ 2 ≤ 1 / 4 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 4)]
        linarith
      calc g' x = (Real.log 2 / δ) * (e / (1 + e) ^ 2) := by dsimp only [g']; ring
        _ ≤ (Real.log 2 / δ) * (1 / 4) := mul_le_mul_of_nonneg_left hrat (by positivity)
        _ ≤ (1 / δ) * 1 := by
            refine mul_le_mul (div_le_div_of_nonneg_right hlog2_le hδ.le) (by norm_num)
              (by norm_num) (by positivity)
        _ = 1 / δ := mul_one _
    have hmean (a b : ℝ) (hab : a < b) : |g b - g a| ≤ (1 / δ) * (b - a) := by
      obtain ⟨c, _, hmv⟩ := exists_hasDerivAt_eq_slope g g' hab
        (fun x _ ↦ (hgderiv x).continuousAt.continuousWithinAt)
        (fun x _ ↦ hgderiv x)
      have hsub : 0 < b - a := sub_pos.mpr hab
      have hdiff : g b - g a = g' c * (b - a) := by rw [hmv, div_mul_cancel₀ _ hsub.ne']
      rw [hdiff, abs_mul, abs_of_pos hsub]
      exact mul_le_mul_of_nonneg_right (hg'_bound c) hsub.le
    rcases lt_trichotomy s t with hlt | rfl | hgt
    · rw [abs_sub_comm (g s), abs_sub_comm s, abs_of_pos (sub_pos.mpr hlt)]
      exact hmean s t hlt
    · simp
    · rw [abs_of_pos (sub_pos.mpr hgt)]
      exact hmean t s hgt

/-- Piecewise-quadratic Huber–ReLU smoothing with exact rational piecewise-linear derivative
$\sigma_{\mathrm{quad}}'(t) = \mathrm{clamp}_{[0, 1]}((t + \delta)/(2\delta))$. -/
@[expose] noncomputable def quadSmooth {δ : ℝ} (hδ : 0 < δ) : SmoothReLU δ (1 / δ) where
  fn t := if t ≤ -δ then 0 else if t ≤ δ then (t + δ) ^ 2 / (4 * δ) else t
  deriv t := max 0 (min 1 ((t + δ) / (2 * δ)))
  hasDeriv t := by
    have hquad (x : ℝ) : HasDerivAt (fun u ↦ (u + δ) ^ 2 / (4 * δ)) ((x + δ) / (2 * δ)) x := by
      have h1 : HasDerivAt (fun u ↦ u + δ) 1 x := (hasDerivAt_id x).add_const δ
      have h2 : HasDerivAt (fun u ↦ (u + δ) ^ 2) (2 * (x + δ) ^ 1 * 1) x := h1.pow 2
      convert h2.div_const (4 * δ) using 1
      field_simp [hδ.ne']; ring
    rcases lt_trichotomy t (-δ) with hlt | rfl | hgt1
    · have hev : (fun u ↦ if u ≤ -δ then (0 : ℝ) else if u ≤
      δ then (u + δ) ^ 2 / (4 * δ) else u) =ᶠ[
          nhds t] fun _ ↦ 0 := by
        filter_upwards [gt_mem_nhds hlt] with u hu
        simp [hu.le]
      have hd : max 0 (min 1 ((t + δ) / (2 * δ))) = 0 := by
        have hneg : (t + δ) / (2 * δ) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
        rw [min_eq_right (by linarith), max_eq_left hneg]
      rw [hd]
      exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
    · have hd : max 0 (min 1 ((-δ + δ) / (2 * δ))) = 0 := by simp
      rw [hd]
      rw [hasDerivAt_iff_tendsto_slope_zero]
      refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
      filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ)
        (lt_min (by positivity : 0 < 2 * δ) (by positivity : 0 < 4 * δ * ε)))] with h hh
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hh
      have hlt2δ : |h| < 2 * δ := lt_of_lt_of_le hh (min_le_left _ _)
      have hltε : |h| < 4 * δ * ε := lt_of_lt_of_le hh (min_le_right _ _)
      rw [Real.dist_eq, sub_zero]
      by_cases h0 : h = 0
      · simp [h0, hε]
      · by_cases hpos : 0 < h
        · have hle1 : ¬(-δ + h ≤ -δ) := by linarith
          have hle2 : -δ + h ≤ δ := by
            have := (abs_lt.mp hlt2δ).2
            linarith
          have hval : (if -δ + h ≤ -δ then (0 : ℝ) else if -δ + h ≤
            δ then (-δ + h + δ) ^ 2 / (4 * δ)
              else -δ + h) = h ^ 2 / (4 * δ) := by
            simp only [hle1, ↓reduceIte, hle2]; ring
          have hval0 : (if -δ ≤ -δ then (0 : ℝ) else if -δ ≤ δ then (-δ + δ) ^ 2 / (4 * δ)
              else -δ) = 0 := by simp
          rw [hval, hval0, sub_zero, smul_eq_mul, inv_mul_eq_div,
            show h ^ 2 / (4 * δ) / h = h / (4 * δ) by field_simp [h0],
            abs_div, abs_of_pos (by positivity : 0 < 4 * δ), div_lt_iff₀ (by positivity)]
          linarith
        · have hneg : -δ + h ≤ -δ := by linarith
          simp [hneg, hε]
    · rcases lt_trichotomy t δ with hlt2 | hteq | hgt2
      · have hev : (fun u ↦ if u ≤ -δ then (0 : ℝ) else if u ≤
        δ then (u + δ) ^ 2 / (4 * δ) else u) =ᶠ[
            nhds t] fun u ↦ (u + δ) ^ 2 / (4 * δ) := by
          filter_upwards [Ioo_mem_nhds hgt1 hlt2] with u hu
          have h1 : ¬(u ≤ -δ) := not_le.mpr hu.1
          simp [h1, hu.2.le]
        have hd : max 0 (min 1 ((t + δ) / (2 * δ))) = (t + δ) / (2 * δ) := by
          have h0 : 0 ≤ (t + δ) / (2 * δ) := div_nonneg (by linarith) (by positivity)
          have h1 : (t + δ) / (2 * δ) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
          rw [min_eq_right h1, max_eq_right h0]
        rw [hd]
        exact (hquad t).congr_of_eventuallyEq hev
      · subst t
        have hd : max 0 (min 1 ((δ + δ) / (2 * δ))) = 1 := by
          have : (δ + δ) / (2 * δ) = 1 := by field_simp [hδ.ne']; ring
          rw [this]; norm_num
        rw [hd]
        rw [hasDerivAt_iff_tendsto_slope_zero]
        refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ)
          (lt_min (by positivity : 0 < 2 * δ) (by positivity : 0 < 4 * δ * ε)))] with h
          (h0 : h ≠ 0) hh
        rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hh
        have hlt2δ : |h| < 2 * δ := lt_of_lt_of_le hh (min_le_left _ _)
        have hltε : |h| < 4 * δ * ε := lt_of_lt_of_le hh (min_le_right _ _)
        rw [Real.dist_eq]
        have hval0 : (if δ ≤ -δ then (0 : ℝ) else if δ ≤ δ then (δ + δ) ^ 2 / (4 * δ) else δ) =
          δ := by
          have hnot : ¬(δ ≤ -δ) := by linarith
          simp only [hnot, ↓reduceIte, le_refl]
          field_simp [hδ.ne']; ring
        by_cases hpos : 0 < h
        · have h1 : ¬(δ + h ≤ -δ) := by linarith
          have h2 : ¬(δ + h ≤ δ) := by linarith
          have hval : (if δ + h ≤ -δ then (0 : ℝ) else if δ + h ≤ δ then (δ + h + δ) ^ 2 / (4 * δ)
              else δ + h) = δ + h := by simp [h1, h2]
          rw [hval, hval0, add_sub_cancel_left, smul_eq_mul, inv_mul_cancel₀ h0, sub_self,
            abs_zero]
          exact hε
        · have h1 : ¬(δ + h ≤ -δ) := by
            have := (abs_lt.mp hlt2δ).1
            linarith
          have h2 : δ + h ≤ δ := by linarith
          have hval : (if δ + h ≤ -δ then (0 : ℝ) else if δ + h ≤ δ then (δ + h + δ) ^ 2 / (4 * δ)
              else δ + h) = (2 * δ + h) ^ 2 / (4 * δ) := by
            simp only [h1, ↓reduceIte, h2]; ring
          rw [hval, hval0, smul_eq_mul]
          have hsimp : h⁻¹ * ((2 * δ + h) ^ 2 / (4 * δ) - δ) - 1 = h / (4 * δ) := by
            field_simp [hδ.ne', h0]; ring
          rw [hsimp, abs_div, abs_of_pos (by positivity : 0 < 4 * δ), div_lt_iff₀ (by positivity)]
          linarith
      · have hev : (fun u ↦ if u ≤ -δ then (0 : ℝ) else if u ≤
        δ then (u + δ) ^ 2 / (4 * δ) else u) =ᶠ[
            nhds t] fun u ↦ u := by
          filter_upwards [lt_mem_nhds hgt2] with u hu
          have h1 : ¬(u ≤ -δ) := by linarith
          have h2 : ¬(u ≤ δ) := not_le.mpr hu
          simp [h1, h2]
        have hd : max 0 (min 1 ((t + δ) / (2 * δ))) = 1 := by
          have hge1 : 1 ≤ (t + δ) / (2 * δ) := (one_le_div (by positivity)).mpr (by linarith)
          rw [min_eq_left hge1]; norm_num
        rw [hd]
        exact (hasDerivAt_id t).congr_of_eventuallyEq hev
  deriv_nonneg t := le_max_left _ _
  deriv_le_one t := max_le zero_le_one (min_le_left _ _)
  deriv_mono := by
    intro s t hst
    refine max_le_max_left 0 (min_le_min_left 1 ?_)
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  ge_max t := by
    split_ifs with h1 h2
    · refine max_le le_rfl (by linarith)
    · refine max_le (by positivity) ?_
      have hdiff : (t + δ) ^ 2 / (4 * δ) - t = (t - δ) ^ 2 / (4 * δ) := by
        field_simp [hδ.ne']; ring
      have : 0 ≤ (t - δ) ^ 2 / (4 * δ) := by positivity
      linarith
    · exact max_le (by linarith) le_rfl
  at_zero_le := by
    have hnot : ¬((0 : ℝ) ≤ -δ) := by linarith
    simp only [hnot, ↓reduceIte, hδ.le, zero_add]
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  deriv_lipschitz s t := by
    have hclamp (a b : ℝ) : |max 0 (min 1 a) - max 0 (min 1 b)| ≤ |a - b| := by
      have h1 : |max 0 (min 1 a) - max 0 (min 1 b)| ≤ |min 1 a - min 1 b| := by
        rw [abs_le]
        constructor <;> cases le_total 0 (min 1 a) <;> cases le_total 0 (min 1 b) <;>
          simp only [max_eq_left, max_eq_right, *] <;> linarith [le_abs_self (min 1 a - min 1 b),
            neg_le_abs (min 1 a - min 1 b)]
      have h2 : |min 1 a - min 1 b| ≤ |a - b| := by
        rw [abs_le]
        constructor <;> cases le_total 1 a <;> cases le_total 1 b <;>
          simp only [min_eq_left, min_eq_right, *] <;> linarith [le_abs_self (a - b),
            neg_le_abs (a - b)]
      exact h1.trans h2
    refine (hclamp _ _).trans ?_
    have hsub : (s + δ) / (2 * δ) - (t + δ) / (2 * δ) = (s - t) / (2 * δ) := by ring
    rw [hsub, abs_div, abs_of_pos (by positivity : 0 < 2 * δ)]
    have : |s - t| / (2 * δ) = (1 / (2 * δ)) * |s - t| := by ring
    rw [this]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    exact one_div_le_one_div_of_le hδ (by linarith)

end SmoothReLUs

/-! ### Rejection-Conditioned Tilted Distribution (`t1.tex:35-37`) -/

section TiltedDistribution

variable {Ω : Type*} [Fintype Ω]

/-- Tilted distribution $dP^*(x) = \frac{dP(x) \cdot p(x)}{\mathbb{E}_P[p]}$ obtained by rejection
sampling from `P` with acceptance probabilities `p : Ω → [0, 1]` (`t1.tex:35-37`). -/
@[expose] noncomputable def tiltPMF (P : PMF Ω) (p : Ω → ℝ) (hp0 : ∀ x, 0 ≤ p x)
    (hmean : 0 < expectPMF P p) : PMF Ω :=
  ⟨fun x ↦ ENNReal.ofReal ((P x).toReal * p x / expectPMF P p), by
    have hnn (x : Ω) : 0 ≤ (P x).toReal * p x / expectPMF P p :=
      div_nonneg (mul_nonneg ENNReal.toReal_nonneg (hp0 x)) hmean.le
    have hsum : (∑ x : Ω, ENNReal.ofReal ((P x).toReal * p x / expectPMF P p)) = 1 := by
      rw [← ENNReal.ofReal_sum_of_nonneg fun x _ ↦ hnn x, ← sum_div, ← expectPMF_eq_sum,
        div_self hmean.ne', ENNReal.ofReal_one]
    rw [← hsum]
    exact hasSum_fintype _⟩

/-- Support of `tiltPMF P p` is contained in `P.support`. -/
theorem tiltPMF_support_subset {P : PMF Ω} {p : Ω → ℝ} {hp0 : ∀ x, 0 ≤ p x}
    {hmean : 0 < expectPMF P p} :
    (tiltPMF P p hp0 hmean).support ⊆ P.support := by
  intro x hx
  rw [PMF.mem_support_iff] at hx ⊢
  intro hP0
  apply hx
  change ENNReal.ofReal ((P x).toReal * p x / expectPMF P p) = 0
  simp [hP0]

/-- Expectation under `tiltPMF P p` is
$\mathbb{E}_{P^*}[f] = \langle f, p \rangle_P / \mathbb{E}_P[p]$. -/
theorem expectPMF_tiltPMF {P : PMF Ω} {p : Ω → ℝ} (hp0 : ∀ x, 0 ≤ p x)
    (hmean : 0 < expectPMF P p) (f : Ω → ℝ) :
    expectPMF (tiltPMF P p hp0 hmean) f = innerPMF P f p / expectPMF P p := by
  rw [expectPMF_eq_sum, innerPMF_eq_expectPMF, expectPMF_eq_sum, sum_div]
  refine sum_congr rfl fun x _ ↦ ?_
  have hnn : 0 ≤ (P x).toReal * p x / expectPMF P p :=
    div_nonneg (mul_nonneg ENNReal.toReal_nonneg (hp0 x)) hmean.le
  have hval : (tiltPMF P p hp0 hmean x).toReal = (P x).toReal * p x / expectPMF P p :=
    ENNReal.toReal_ofReal hnn
  rw [hval]
  ring

/-- Relative density bound for `tiltPMF`: if $p(x) \le 1$ everywhere, then
$\left\|\frac{dP^*}{dP}\right\|_\infty \le \frac{1}{\mathbb{E}_P[p]}$ (`t1.tex:74`). -/
theorem relDensityLInf_tiltPMF_le {P : PMF Ω} {p : Ω → ℝ} (hp0 : ∀ x, 0 ≤ p x)
    (hp1 : ∀ x, p x ≤ 1) (hmean : 0 < expectPMF P p) :
    relDensityLInf (tiltPMF P p hp0 hmean) P ≤ 1 / expectPMF P p := by
  refine relDensityLInf_le_of_forall (by positivity) fun x ↦ ?_
  have hnn : 0 ≤ (P x).toReal * p x / expectPMF P p :=
    div_nonneg (mul_nonneg ENNReal.toReal_nonneg (hp0 x)) hmean.le
  have hval : (tiltPMF P p hp0 hmean x).toReal = (P x).toReal * p x / expectPMF P p :=
    ENNReal.toReal_ofReal hnn
  rw [hval, one_div_mul_eq_div]
  exact div_le_div_of_nonneg_right (mul_le_of_le_one_right ENNReal.toReal_nonneg (hp1 x)) hmean.le

end TiltedDistribution

/-! ### Garrigos–Gower Lemma 2.28 and SGD Convergence (`a1.tex:13-42`) -/

section SmoothSGD

/-- **Garrigos–Gower Lemma 2.28** (`a1.tex:40-42`), derived from
`norm_sq_le_of_lipschitzWith_hasFDerivAt`: if $F : \mathbb{R}^d \to \mathbb{R}$ is $R$-smooth
and achieves its global minimum at $\hat{x}$, then $\frac{1}{2R} \|\nabla F(x)\|_2^2 \le F(x) -
F(\hat{x})$. -/
theorem smooth_convex_grad_norm_sq_le {d : ℕ} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {grad : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {R : ℝ} (hR : 0 < R)
    (hderiv : ∀ x,
      HasFDerivAt F ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))) (grad x)) x)
    (hlip : ∀ x y, ‖grad x - grad y‖ ≤ R * ‖x - y‖)
    {xHat : EuclideanSpace ℝ (Fin d)} (hmin : ∀ x, F xHat ≤ F x)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖grad x‖ ^ 2 / (2 * R) ≤ F x - F xHat := by
  let G : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ F y - F xHat
  let f' : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
    fun y ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))) (grad y)
  have hGderiv (y : EuclideanSpace ℝ (Fin d)) : HasFDerivAt G (f' y) y :=
    (hderiv y).sub_const (F xHat)
  let β : NNReal := ⟨R, hR.le⟩
  have hflip : LipschitzWith β f' := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro y z
    rw [dist_eq_norm, dist_eq_norm]
    have hlin : f' y - f' z =
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))) (grad y - grad z) := by
      simp [f', map_sub]
    rw [hlin, LinearIsometryEquiv.norm_map]
    exact hlip y z
  have hG0 : ∀ y, 0 ≤ G y := fun y ↦ sub_nonneg.mpr (hmin y)
  have hsb := norm_sq_le_of_lipschitzWith_hasFDerivAt hGderiv hflip hG0 x
  have hnorm : ‖f' x‖ = ‖grad x‖ := LinearIsometryEquiv.norm_map _ _
  rw [hnorm] at hsb
  rw [div_le_iff₀ (by positivity)]
  dsimp only [β, G] at hsb
  change ‖grad x‖ ^ 2 ≤ 2 * R * (F x - F xHat) at hsb
  linarith

/-- **Stochastic Gradient Descent Convergence for General Distributions** (`thm:sgd`,
`a1.tex:13-19`, with explicit starting radius $B \ge \|x_0 - \hat{x}\|_2$), recalling
`Cslib.MachineLearning.integral_trueRisk_sgd_average_le`. -/
theorem sgd_convergence_measure {Z : Type*} [MeasurableSpace Z] {d T : ℕ} (hT : 0 < T)
    [MeasurableSpace (EuclideanSpace ℝ (Fin d))] [BorelSpace (EuclideanSpace ℝ (Fin d))]
    {D : MeasureTheory.Measure Z} [MeasureTheory.IsProbabilityMeasure D]
    {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    (hℓ : Measurable (Function.uncurry ℓ))
    {g : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d)}
    (hgm : Measurable (Function.uncurry g))
    (hsub : ∀ z x y, ℓ x z + ⟪g x z, y - x⟫ ≤ ℓ y z)
    {K : ℝ} (hK : 0 < K) (hgK : ∀ z x, ‖g x z‖ ≤ K)
    {x₀ xHat : EuclideanSpace ℝ (Fin d)} (hint : MeasureTheory.Integrable (ℓ x₀) D)
    {B : ℝ} (hB : 0 < B) (hdist : ‖x₀ - xHat‖ ≤ B) :
    ∫ S : Fin T → Z, Cslib.MachineLearning.trueRisk ℓ D
        ((T : ℝ)⁻¹ • ∑ t : Fin T,
          Cslib.MachineLearning.sgd id (fun _ ↦ B / (K * Real.sqrt T)) g x₀ S t)
        ∂MeasureTheory.Measure.pi (fun _ ↦ D) ≤
      Cslib.MachineLearning.trueRisk ℓ D xHat + B * K / Real.sqrt T :=
  Cslib.MachineLearning.integral_trueRisk_sgd_average_le hT convex_univ
    Cslib.MachineLearning.OnlineLearning.OCO.isPythagoreanProjection_id measurable_id
    hℓ hgm (fun z x _ y _ ↦ hsub z x y) hK (fun z x _ ↦ hgK z x)
    (Set.mem_univ x₀) hint (Set.mem_univ xHat) hB hdist

/-- Finite-PMF average iterate of unconstrained SGD with constant step size `η` starting at `0`. -/
@[expose] noncomputable def sgdAverage {Ω : Type*} {d T : ℕ}
    (g : EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d))
    (η : ℝ) (S : Fin T → Ω) : EuclideanSpace ℝ (Fin d) :=
  (T : ℝ)⁻¹ • ∑ t : Fin T, Cslib.MachineLearning.sgd id (fun _ ↦ η) g 0 S t

/-- Expected excess risk bound for unconstrained SGD on a finite `PMF Ω`:
$\mathbb{E}_{S \sim P^{\otimes T}}[F(\bar{w}(S)) - F(u)] \le \frac{\|u\|_2^2}{2 \eta T} +
\frac{\eta K^2}{2}$. -/
theorem expectPMF_sgdAverage_excess_le {Ω : Type*} [Fintype Ω] {d T : ℕ} (hT : 0 < T)
    (P : PMF Ω)
    {ℓ : EuclideanSpace ℝ (Fin d) → Ω → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d)}
    (hsub : ∀ x w u, ℓ w x + ⟪g w x, u - w⟫ ≤ ℓ u x)
    {K : ℝ} (hgK : ∀ x w, ‖g w x‖ ≤ K)
    {η : ℝ} (hη : 0 < η) (u : EuclideanSpace ℝ (Fin d)) :
    let F : EuclideanSpace ℝ (Fin d) → ℝ := fun w ↦ expectPMF P (ℓ w)
    expectPMF (iidPMF T P) (fun S ↦ F (sgdAverage g η S) - F u) ≤
      ‖u‖ ^ 2 / (2 * η * T) + η * K ^ 2 / 2 := by
  intro F
  let iter : (Fin T → Ω) → ℕ → EuclideanSpace ℝ (Fin d) :=
    Cslib.MachineLearning.sgd id (fun _ ↦ η) g 0
  have hconvF : ∀ (S : Fin T → Ω),
      F (sgdAverage g η S) ≤ (T : ℝ)⁻¹ * ∑ t : Fin T, F (iter S t) := by
    intro S
    -- Convexity of `ℓ · x` from the first-order subgradient inequality.
    have hconv_x (x : Ω) :
        ℓ (sgdAverage g η S) x ≤ (T : ℝ)⁻¹ * ∑ t : Fin T, ℓ (iter S t) x := by
      have h1 (t : Fin T) :
          ℓ (sgdAverage g η S) x + ⟪g (sgdAverage g η S) x, iter S t - sgdAverage g η S⟫ ≤
            ℓ (iter S t) x := hsub x _ _
      have hsum := sum_le_sum fun t (_ : t ∈ univ) ↦ h1 t
      rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← inner_sum] at hsum
      have hdiff0 : ∑ t : Fin T, (iter S t - sgdAverage g η S) = 0 := by
        rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, sgdAverage,
          ← Nat.cast_smul_eq_nsmul ℝ T, smul_smul, mul_inv_cancel₀ (Nat.cast_pos.mpr hT).ne',
          one_smul, sub_self]
      rw [hdiff0, inner_zero_right, add_zero] at hsum
      have hTR : (0 : ℝ) < T := Nat.cast_pos.mpr hT
      have := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hTR.le)
      rwa [← mul_assoc, inv_mul_cancel₀ hTR.ne', one_mul] at this
    calc F (sgdAverage g η S) = expectPMF P (ℓ (sgdAverage g η S)) := rfl
      _ ≤ expectPMF P (fun x ↦ (T : ℝ)⁻¹ * ∑ t : Fin T, ℓ (iter S t) x) :=
          expectPMF_mono P hconv_x
      _ = (T : ℝ)⁻¹ * ∑ t : Fin T, F (iter S t) := by
          rw [expectPMF_const_mul, expectPMF_sum]
  -- Deterministic per-sample regret bound by telescoping `‖iter S t - u‖^2`.
  have hregret (S : Fin T → Ω) :
      ∑ t : Fin T, (ℓ (iter S t) (S t) - ℓ u (S t)) ≤
        ‖u‖ ^ 2 / (2 * η) + η * K ^ 2 * T / 2 := by
    have hstep (t : Fin T) :
        2 * η * (ℓ (iter S t) (S t) - ℓ u (S t)) ≤
          ‖iter S t - u‖ ^ 2 - ‖iter S (t.val + 1) - u‖ ^ 2 + η ^ 2 * K ^ 2 := by
      have hupd : iter S (t.val + 1) = iter S t - η • g (iter S t) (S t) := by
        simp [iter, Cslib.MachineLearning.sgd_def,
          Cslib.MachineLearning.OnlineLearning.OCO.ogd_succ, t.isLt]
      have hsq : ‖iter S (t.val + 1) - u‖ ^ 2 =
          ‖iter S t - u‖ ^ 2 - 2 * η * ⟪iter S t - u, g (iter S t) (S t)⟫ +
            η ^ 2 * ‖g (iter S t) (S t)‖ ^ 2 := by
        rw [hupd, show iter S t - η • g (iter S t) (S t) - u =
            (iter S t - u) - η • g (iter S t) (S t) by abel,
          norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hη.le, mul_pow, inner_smul_right]
        ring
      have hsubt := hsub (S t) (iter S t) u
      have hinn : ℓ (iter S t) (S t) - ℓ u (S t) ≤ ⟪iter S t - u, g (iter S t) (S t)⟫ := by
        rw [real_inner_comm, show iter S t - u = -(u - iter S t) by abel, inner_neg_right]
        linarith
      have hgn : ‖g (iter S t) (S t)‖ ^ 2 ≤ K ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hgK (S t) (iter S t)) 2
      nlinarith [sq_nonneg η]
    have hsum := sum_le_sum fun t (_ : t ∈ univ) ↦ hstep t
    rw [← mul_sum] at hsum
    have htele_gen : ∀ (m : ℕ) (a : ℕ → ℝ), ∑ i ∈ range m, (a i - a (i + 1)) = a 0 - a m := by
      intro m a
      induction m with
      | zero => simp
      | succ m ih => rw [Finset.sum_range_succ, ih]; ring
    have htele : ∑ t : Fin T, (‖iter S t - u‖ ^ 2 - ‖iter S (t.val + 1) - u‖ ^ 2) =
        ‖iter S 0 - u‖ ^ 2 - ‖iter S T - u‖ ^ 2 := by
      rw [Fin.sum_univ_eq_sum_range (fun k ↦ ‖iter S k - u‖ ^ 2 - ‖iter S (k + 1) - u‖ ^ 2)]
      exact htele_gen T (fun k ↦ ‖iter S k - u‖ ^ 2)
    have h0 : ‖iter S 0 - u‖ ^ 2 = ‖u‖ ^ 2 := by
      simp [iter, Cslib.MachineLearning.sgd_def,
        Cslib.MachineLearning.OnlineLearning.OCO.ogd_zero]
    have hsumR : ∑ t : Fin T,
          (‖iter S t - u‖ ^ 2 - ‖iter S (t.val + 1) - u‖ ^ 2 + η ^ 2 * K ^ 2) =
        ‖u‖ ^ 2 - ‖iter S T - u‖ ^ 2 + (T : ℝ) * (η ^ 2 * K ^ 2) := by
      rw [sum_add_distrib, htele, h0, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hsumR] at hsum
    have hbound : 2 * η * ∑ t : Fin T, (ℓ (iter S t) (S t) - ℓ u (S t)) ≤
        ‖u‖ ^ 2 + (T : ℝ) * (η ^ 2 * K ^ 2) := by
      linarith [sq_nonneg ‖iter S T - u‖]
    have h2η : 0 < 2 * η := by positivity
    rw [← le_div_iff₀' h2η] at hbound
    refine hbound.trans_eq ?_
    field_simp [hη.ne']
  -- Online-to-batch identity: `E_S [ℓ (iter S t) (S t)] = E_S [F (iter S t)]` since `iter S t`
  -- does not depend on `S t`.
  have hotb (t : Fin T) :
      expectPMF (iidPMF T P) (fun S ↦ ℓ (iter S t) (S t)) =
        expectPMF (iidPMF T P) (fun S ↦ F (iter S t)) := by
    classical
    have hfactor (S : Fin T → Ω) (x : Ω) :
        iter (Function.update S t x) t = iter S t :=
      Cslib.MachineLearning.sgd_update id (fun _ ↦ η) g 0 S t x
    have hval (S : Fin T → Ω) : (iidPMF T P S).toReal = ∏ j : Fin T, (P (S j)).toReal := by
      change (∏ j, P (S j)).toReal = _
      exact ENNReal.toReal_prod _ _
    have hLHS : expectPMF (iidPMF T P) (fun S ↦ ℓ (iter S t) (S t)) =
        ∑ S : Fin T → Ω, (∏ j ∈ univ.erase t, (P (S j)).toReal) *
          ((P (S t)).toReal * ℓ (iter S t) (S t)) := by
      rw [expectPMF_eq_sum]
      refine sum_congr rfl fun S _ ↦ ?_
      rw [hval S, ← mul_prod_erase univ _ (mem_univ t)]
      ring
    have hRHS : expectPMF (iidPMF T P) (fun S ↦ F (iter S t)) =
        ∑ S : Fin T → Ω, (∏ j ∈ univ.erase t, (P (S j)).toReal) *
          ((P (S t)).toReal * ∑ x : Ω, (P x).toReal * ℓ (iter S t) x) := by
      rw [expectPMF_eq_sum]
      refine sum_congr rfl fun S _ ↦ ?_
      simp only [F, expectPMF_eq_sum]
      rw [hval S, ← mul_prod_erase univ _ (mem_univ t)]
      ring
    rw [hLHS, hRHS]
    -- Reindex both sides over `(S', x)` where `S' = S` off `t` and `x = S t`.
    have hswap : ∀ x : Ω,
        ∑ S : Fin T → Ω, (∏ j ∈ univ.erase t, (P (S j)).toReal) *
            ((P (S t)).toReal * ((P x).toReal * ℓ (iter S t) x)) =
          (P x).toReal * ∑ S : Fin T → Ω, (∏ j ∈ univ.erase t, (P (S j)).toReal) *
            ((P (S t)).toReal * ℓ (iter S t) x) := fun x ↦ by
      rw [mul_sum]
      exact sum_congr rfl fun S _ ↦ by ring
    have hRHS2 : ∑ S : Fin T → Ω, (∏ j ∈ univ.erase t, (P (S j)).toReal) *
          ((P (S t)).toReal * ∑ x : Ω, (P x).toReal * ℓ (iter S t) x) =
        ∑ x : Ω, (P x).toReal * ∑ S : Fin T → Ω, (∏ j ∈ univ.erase t, (P (S j)).toReal) *
          ((P (S t)).toReal * ℓ (iter S t) x) := by
      have hdist (S : Fin T → Ω) :
          (∏ j ∈ univ.erase t, (P (S j)).toReal) *
              ((P (S t)).toReal * ∑ x : Ω, (P x).toReal * ℓ (iter S t) x) =
            ∑ x : Ω, (∏ j ∈ univ.erase t, (P (S j)).toReal) *
              ((P (S t)).toReal * ((P x).toReal * ℓ (iter S t) x)) := by
        simp only [mul_sum]
      simp_rw [hdist]
      rw [sum_comm]
      exact sum_congr rfl fun x _ ↦ hswap x
    rw [hRHS2]
    -- For each `x`, summing over `S t` collapses `∑_a P(a) = 1` because `iter S t` ignores `S t`.
    have hcol (x : Ω) :
        ∑ S : Fin T → Ω, (∏ j ∈ univ.erase t, (P (S j)).toReal) *
            ((P (S t)).toReal * ℓ (iter S t) x) =
          ∑ S : Fin T → Ω, if S t = x then
            (∏ j ∈ univ.erase t, (P (S j)).toReal) * ℓ (iter S t) x else 0 := by
      -- Group by `Function.update S t x`.
      have hupdate (a : Ω) :
          ∑ S ∈ univ.filter (fun S : Fin T → Ω ↦ S t = a),
              (∏ j ∈ univ.erase t, (P (S j)).toReal) * ((P (S t)).toReal * ℓ (iter S t) x) =
            (P a).toReal * ∑ S ∈ univ.filter (fun S : Fin T → Ω ↦ S t = x),
              (∏ j ∈ univ.erase t, (P (S j)).toReal) * ℓ (iter S t) x := by
        rw [mul_sum]
        refine Finset.sum_nbij' (fun S ↦ Function.update S t x) (fun S ↦ Function.update S t a)
          ?_ ?_ ?_ ?_ ?_
        · intro S _; simp
        · intro S _; simp
        · intro S hS
          have hSt : S t = a := (mem_filter.mp hS).2
          funext j
          by_cases hj : j = t
          · subst hj; simp [hSt]
          · simp [hj]
        · intro S hS
          have hSt : S t = x := (mem_filter.mp hS).2
          funext j
          by_cases hj : j = t
          · subst hj; simp [hSt]
          · simp [hj]
        · intro S hS
          have hSt : S t = a := (mem_filter.mp hS).2
          have hprod : ∏ j ∈ univ.erase t, (P (Function.update S t x j)).toReal =
              ∏ j ∈ univ.erase t, (P (S j)).toReal :=
            prod_congr rfl fun j hj ↦ by simp [(mem_erase.mp hj).1]
          rw [hprod, hfactor S x, hSt]
          ring
      have hpart : ∑ S : Fin T → Ω, (∏ j ∈ univ.erase t, (P (S j)).toReal) *
            ((P (S t)).toReal * ℓ (iter S t) x) =
          ∑ a : Ω, ∑ S ∈ univ.filter (fun S : Fin T → Ω ↦ S t = a),
            (∏ j ∈ univ.erase t, (P (S j)).toReal) * ((P (S t)).toReal * ℓ (iter S t) x) := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := fun S : Fin T → Ω ↦ S t) (fun _ _ ↦ mem_univ _)]
      rw [hpart]
      simp_rw [hupdate, ← sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul, sum_filter]
    simp_rw [hcol, mul_sum, mul_ite, mul_zero]
    rw [sum_comm]
    refine sum_congr rfl fun S _ ↦ ?_
    rw [Finset.sum_eq_single (S t)]
    · simp only [↓reduceIte]; ring
    · intro x _ hx; simp [Ne.symm hx]
    · intro h; exact False.elim (h (mem_univ _))
  -- Combine convexity, online-to-batch, and regret.
  have hTR : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have h1 : expectPMF (iidPMF T P) (fun S ↦ F (sgdAverage g η S) - F u) ≤
      (T : ℝ)⁻¹ * ∑ t : Fin T, (expectPMF (iidPMF T P) (fun S ↦ F (iter S t)) - F u) := by
    have hpt (S : Fin T → Ω) :
        F (sgdAverage g η S) - F u ≤ (T : ℝ)⁻¹ * ∑ t : Fin T, (F (iter S t) - F u) := by
      have hc := hconvF S
      rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_sub,
        ← mul_assoc, inv_mul_cancel₀ hTR.ne', one_mul]
      linarith
    calc expectPMF (iidPMF T P) (fun S ↦ F (sgdAverage g η S) - F u)
        ≤ expectPMF (iidPMF T P) (fun S ↦ (T : ℝ)⁻¹ * ∑ t : Fin T, (F (iter S t) - F u)) :=
          expectPMF_mono _ hpt
      _ = (T : ℝ)⁻¹ * ∑ t : Fin T, (expectPMF (iidPMF T P) (fun S ↦ F (iter S t)) - F u) := by
          rw [expectPMF_const_mul, expectPMF_sum]
          congr 1
          refine sum_congr rfl fun t _ ↦ ?_
          rw [expectPMF_sub, expectPMF_const]
  have h2 : ∑ t : Fin T, (expectPMF (iidPMF T P) (fun S ↦ F (iter S t)) - F u) =
      expectPMF (iidPMF T P) (fun S ↦ ∑ t : Fin T, (ℓ (iter S t) (S t) - ℓ u (S t))) := by
    rw [expectPMF_sum]
    refine sum_congr rfl fun t _ ↦ ?_
    rw [expectPMF_sub, hotb t]
    congr 1
    exact (expectPMF_iidPMF_coord P (ℓ u) t).symm
  refine h1.trans ?_
  rw [h2]
  calc (T : ℝ)⁻¹ * expectPMF (iidPMF T P) (fun S ↦ ∑ t : Fin T, (ℓ (iter S t) (S t) - ℓ u (S t)))
      ≤ (T : ℝ)⁻¹ * (‖u‖ ^ 2 / (2 * η) + η * K ^ 2 * T / 2) :=
        mul_le_mul_of_nonneg_left (expectPMF_le_of_le _ hregret) (inv_nonneg.mpr hTR.le)
    _ = ‖u‖ ^ 2 / (2 * η * T) + η * K ^ 2 / 2 := by
        field_simp [hTR.ne', hη.ne']

/-- High-probability finite-PMF SGD excess risk bound (`thm:sgd`, `a1.tex:13-19`):
with $T = \lceil (B K / (\beta \delta'))^2 \rceil + 1$ steps and step size
$\eta = B / (K \sqrt{T})$, the average SGD iterate satisfies
$F(\bar{w}(S)) \le F(\hat{x}) + \delta'$ with probability at least $1 - \beta$. -/
theorem sgd_convergence_finite {Ω : Type*} [Fintype Ω] {d : ℕ} (P : PMF Ω)
    {ℓ : EuclideanSpace ℝ (Fin d) → Ω → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d)}
    (hsub : ∀ x w u, ℓ w x + ⟪g w x, u - w⟫ ≤ ℓ u x)
    {K : ℝ} (hK : 0 < K) (hgK : ∀ x w, ‖g w x‖ ≤ K)
    {xHat : EuclideanSpace ℝ (Fin d)} (hmin : ∀ w, expectPMF P (ℓ xHat) ≤ expectPMF P (ℓ w))
    {B δ' β : ℝ} (hB : 0 < B) (hdist : ‖xHat‖ ≤ B) (hδ' : 0 < δ') (hβ : 0 < β) :
    let T := Nat.ceil ((B * K / (β * δ')) ^ 2) + 1
    let η := B / (K * Real.sqrt T)
    1 - β ≤ ((iidPMF T P).toOuterMeasure
      {S | expectPMF P (ℓ (sgdAverage g η S)) ≤ expectPMF P (ℓ xHat) + δ'}).toReal := by
  classical
  intro T η
  have hT : 0 < T := Nat.succ_pos _
  have hTR : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hsqrt : 0 < Real.sqrt T := Real.sqrt_pos.mpr hTR
  have hη : 0 < η := div_pos hB (mul_pos hK hsqrt)
  have hexcess := expectPMF_sgdAverage_excess_le hT P hsub hgK hη xHat
  have hbound : expectPMF (iidPMF T P)
      (fun S ↦ expectPMF P (ℓ (sgdAverage g η S)) - expectPMF P (ℓ xHat)) ≤ β * δ' := by
    refine hexcess.trans ?_
    have hnorm_sq : ‖xHat‖ ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hdist 2
    have hcal : ‖xHat‖ ^ 2 / (2 * η * T) + η * K ^ 2 / 2 ≤ B * K / Real.sqrt T := by
      have h1 : ‖xHat‖ ^ 2 / (2 * η * T) ≤ B ^ 2 / (2 * η * T) :=
        div_le_div_of_nonneg_right hnorm_sq (by positivity)
      have h2 : B ^ 2 / (2 * η * T) + η * K ^ 2 / 2 = B * K / Real.sqrt T := by
        simp only [η]
        have hsq : Real.sqrt T * Real.sqrt T = T := Real.mul_self_sqrt hTR.le
        field_simp [hB.ne', hK.ne', hsqrt.ne', hTR.ne']
        nlinarith [hsq]
      linarith
    refine hcal.trans ?_
    have hTge : (B * K / (β * δ')) ^ 2 ≤ (T : ℝ) := by
      have h1 : (B * K / (β * δ')) ^ 2 ≤ (Nat.ceil ((B * K / (β * δ')) ^ 2) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil ((B * K / (β * δ')) ^ 2) : ℝ) ≤ (T : ℝ) := by
        simp only [T, Nat.cast_add, Nat.cast_one]; linarith
      exact h1.trans h2
    have hsqrt_ge : B * K / (β * δ') ≤ Real.sqrt T := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ B * K / (β * δ'))]
      exact Real.sqrt_le_sqrt hTge
    rw [div_le_iff₀ hsqrt]
    have hmul := (div_le_iff₀ (by positivity : 0 < β * δ')).mp hsqrt_ge
    linarith
  have hbad := markov_pmf (iidPMF T P)
    (f := fun S ↦ expectPMF P (ℓ (sgdAverage g η S)) - expectPMF P (ℓ xHat))
    (fun S ↦ sub_nonneg.mpr (hmin _)) hδ'
  have hbad_le : ((iidPMF T P).toOuterMeasure
      {S | δ' ≤ expectPMF P (ℓ (sgdAverage g η S)) - expectPMF P (ℓ xHat)}).toReal ≤ β := by
    refine hbad.trans ?_
    rw [div_le_iff₀ hδ']
    linarith
  rw [← expectPMF_indicator_one] at hbad_le ⊢
  have h1 : (1 : ℝ) = expectPMF (iidPMF T P) (fun _ ↦ 1) := by simp
  have hsum_ge : (1 : ℝ) ≤
      expectPMF (iidPMF T P) (fun S ↦ if expectPMF P (ℓ (sgdAverage g η S)) ≤
        expectPMF P (ℓ xHat) + δ' then (1 : ℝ) else 0) +
      expectPMF (iidPMF T P) (fun S ↦ if δ' ≤ expectPMF P (ℓ (sgdAverage g η S)) -
        expectPMF P (ℓ xHat) then (1 : ℝ) else 0) := by
    rw [h1, ← expectPMF_add]
    refine expectPMF_mono _ fun S ↦ ?_
    by_cases h : expectPMF P (ℓ (sgdAverage g η S)) ≤ expectPMF P (ℓ xHat) + δ'
    · by_cases h2 : δ' ≤ expectPMF P (ℓ (sgdAverage g η S)) - expectPMF P (ℓ xHat) <;>
        simp [h, h2]
    · have h2 : δ' ≤ expectPMF P (ℓ (sgdAverage g η S)) - expectPMF P (ℓ xHat) := by linarith
      simp [h, h2]
  simp only [Set.mem_ofPred_eq] at hbad_le ⊢
  linarith

end SmoothSGD

end Papers.arxiv_2505_01990
