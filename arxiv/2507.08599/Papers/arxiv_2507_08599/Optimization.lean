module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haricharan Balasundaram, Krishna
   Jagannathan, "Learning to Transmit Over Unknown Erasure Channels with Empirical Erasure Rate
   Feedback", arXiv:2507.08599 (v3), https://arxiv.org/abs/2507.08599v3. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_08599.EstimateThenTransmit
public import Papers.arxiv_2507_08599.Windowing

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.IntermediateValue

/-!
# Optimization of Exploration Window and Rate Backoff, and Coupled Regret Bounds

Formalization of the analytic optimization of the Estimate-then-Transmit exploration length
$T_e^*$ and rate backoff $b^*$, the fixed-$\epsilon_{\mathrm{eff}}$ coupled optimization of
$T_e^{**}$, and two-sided $\Theta(T^{2/3})$ regret bounds against the finite-blocklength oracle
for *Learning to Transmit Over Unknown Erasure Channels with Empirical Erasure Rate Feedback*
(`arXiv:2507.08599v3`):

1. **Constant-$(b, \epsilon_{\mathrm{eff}})$ partial optimization of $T_e^*$**: derivative of
   `leadingSuccessBits`, stationarity, strict global maximality, unique $T_e^* \in (0, T)$,
   two-sided $\Theta(T^{2/3})$ scaling, and asymptotic regret bounds.
2. **Fixed-$\epsilon_{\mathrm{eff}}$ coupled optimization of $T_e^{**}$ and $\Theta(T^{2/3})$
   oracle regret**: derivative and global maximality of `leadingSuccessBitsOfErr`, unique
   $T_e^{**} = \Theta(T^{2/3})$, exact agreement at $\epsilon_{\mathrm{eff}} = 1/2$,
   $\Omega(T^{2/3})$ lower bound, two-sided $\Theta(T^{2/3})$ regret against `oracleSuccessBits`,
   and an end-to-end $O(T^{2/3})$ bound for discrete `stepSuccessBits`.
3. **Optimization of the rate backoff $b^*$**: derivative, stationarity, strict global maximality
   on $[0, \infty)$, and unique $b^* > 0$ for `leadingSuccessBitsOfBackoff`.

## Source correspondence

- `3.1_exploration_exploitation.tex`: `\label{thm:NNN_expression_maximization}`,
  `\label{eqn:optimum_NNN}`.
- `appendix_proof_of_theorems.tex`: `\label{appendix:appendix_3}`, `\label{appendix:appendix_4}`.
-/

public section

noncomputable section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology unitInterval

namespace Papers.arxiv_2507_08599

/-! ### 1. Optimization of the Exploration Window $T_e^*$ -/

private lemma unitInterval_mul_one_sub_nonneg (δ : unitInterval) :
    0 ≤ (δ : ℝ) * (1 - (δ : ℝ)) :=
  mul_nonneg δ.2.1 (sub_nonneg.mpr δ.2.2)

private lemma unitInterval_mul_one_sub_pos {δ : unitInterval}
    (hδ0 : 0 < (δ : ℝ)) (hδ1 : (δ : ℝ) < 1) : 0 < (δ : ℝ) * (1 - (δ : ℝ)) :=
  mul_pos hδ0 (sub_pos.mpr hδ1)

private lemma sqrt_var_div_two_pi_mul_eq (δ : unitInterval) (x : ℝ) :
    Real.sqrt ((δ : ℝ) * (1 - (δ : ℝ)) / (2 * Real.pi * x)) =
      Real.sqrt ((δ : ℝ) * (1 - (δ : ℝ)) / (2 * Real.pi)) / Real.sqrt x := by
  rw [← div_div, Real.sqrt_div (div_nonneg (unitInterval_mul_one_sub_nonneg δ) (by positivity))]

private lemma sqrt_cube_eq_mul_sqrt {x : ℝ} (hx : 0 ≤ x) :
    Real.sqrt (x ^ 3) = x * Real.sqrt x := by
  rw [show x ^ 3 = x ^ 2 * x by ring, Real.sqrt_mul (sq_nonneg x), Real.sqrt_sq hx]

private lemma sqrt_var_div_two_pi_mul_cube_eq (δ : unitInterval) {x : ℝ} (hx : 0 ≤ x) :
    Real.sqrt ((δ : ℝ) * (1 - (δ : ℝ)) / (2 * Real.pi * x ^ 3)) =
      Real.sqrt ((δ : ℝ) * (1 - (δ : ℝ)) / (2 * Real.pi)) / (x * Real.sqrt x) := by
  rw [← div_div, Real.sqrt_div (div_nonneg (unitInterval_mul_one_sub_nonneg δ) (by positivity)),
    sqrt_cube_eq_mul_sqrt hx]

/-- Exact derivative of the leading-order normalized throughput
`Te ↦ leadingThroughputFs δ Te b εeff` on $(0, \infty)$. -/
theorem hasDerivAt_leadingThroughputFs_Te (δ : unitInterval) {Te : ℝ} (hTe : 0 < Te)
    (b εeff : ℝ) :
    HasDerivAt (fun x ↦ leadingThroughputFs δ x b εeff)
      ((1 / 2 : ℝ) * Real.sqrt ((δ : ℝ) * (1 - (δ : ℝ)) / (2 * Real.pi * Te ^ 3)) *
        Real.exp (-(gaussianQInv εeff) ^ 2 / 2)) Te := by
  set C : ℝ := Real.sqrt ((δ : ℝ) * (1 - (δ : ℝ)) / (2 * Real.pi))
  set E : ℝ := Real.exp (-(gaussianQInv εeff) ^ 2 / 2)
  have hs_pos : 0 < Real.sqrt Te := Real.sqrt_pos.mpr hTe
  have hd_div : HasDerivAt (fun x ↦ C / Real.sqrt x)
      (-(C * (1 / (2 * Real.sqrt Te))) / Real.sqrt Te ^ 2) Te := by
    simpa using (hasDerivAt_const Te C).fun_div (Real.hasDerivAt_sqrt hTe.ne') hs_pos.ne'
  have hd_term : HasDerivAt (fun x ↦ (1 - (δ : ℝ) - b) * (1 - εeff) - C / Real.sqrt x * E)
      ((1 / 2 : ℝ) * (C / (Te * Real.sqrt Te)) * E) Te := by
    refine ((hasDerivAt_const Te ((1 - (δ : ℝ) - b) * (1 - εeff))).fun_sub
      (hd_div.mul_const E)).congr_deriv ?_
    rw [Real.sq_sqrt hTe.le]; field_simp [hTe.ne', hs_pos.ne']; ring
  rw [sqrt_var_div_two_pi_mul_cube_eq δ hTe.le]
  refine hd_term.congr_of_eventuallyEq ?_
  filter_upwards [eventually_gt_nhds hTe] with x _
  rw [leadingThroughputFs_def, sqrt_var_div_two_pi_mul_eq]

/-- Exact derivative of the leading-order expected number of successfully-decoded information bits
`Te ↦ leadingSuccessBits δ T Te b εeff` on $(0, \infty)$:
$$\frac{\partial \mathcal{N}}{\partial T_e} = \frac{1}{2}(T + T_e)
\sqrt{\frac{\delta(1 - \delta)}{2\pi T_e^3}} e^{-(Q^{-1}(\epsilon_{\mathrm{eff}}))^2 / 2}
- (1 - \delta - b)(1 - \epsilon_{\mathrm{eff}}).$$ -/
theorem hasDerivAt_leadingSuccessBits_Te (δ : unitInterval) (T : ℝ) {Te : ℝ} (hTe : 0 < Te)
    (b εeff : ℝ) :
    HasDerivAt (fun x ↦ leadingSuccessBits δ T x b εeff)
      ((1 / 2 : ℝ) * (T + Te) * Real.sqrt ((δ : ℝ) * (1 - (δ : ℝ)) / (2 * Real.pi * Te ^ 3)) *
        Real.exp (-(gaussianQInv εeff) ^ 2 / 2) - (1 - (δ : ℝ) - b) * (1 - εeff)) Te := by
  have hd1 : HasDerivAt (fun x ↦ T - x) (-1) Te := by
    simpa using (hasDerivAt_const Te T).fun_sub (hasDerivAt_id Te)
  rw [show (fun x ↦ leadingSuccessBits δ T x b εeff) =
    fun x ↦ (T - x) * leadingThroughputFs δ x b εeff from
    funext fun x ↦ leadingSuccessBits_def δ T x b εeff]
  refine (hd1.fun_mul (hasDerivAt_leadingThroughputFs_Te δ hTe b εeff)).congr_deriv ?_
  have hs_pos : 0 < Real.sqrt Te := Real.sqrt_pos.mpr hTe
  rw [leadingThroughputFs_def, sqrt_var_div_two_pi_mul_eq,
    sqrt_var_div_two_pi_mul_cube_eq δ hTe.le]
  field_simp [hTe.ne', hs_pos.ne']; ring

/-- Pointwise `deriv` formula for `Te ↦ leadingSuccessBits δ T Te b εeff` on $(0, \infty)$. -/
theorem deriv_leadingSuccessBits_Te (δ : unitInterval) (T : ℝ) {Te : ℝ} (hTe : 0 < Te)
    (b εeff : ℝ) :
    deriv (fun x ↦ leadingSuccessBits δ T x b εeff) Te =
      (1 / 2 : ℝ) * (T + Te) * Real.sqrt ((δ : ℝ) * (1 - (δ : ℝ)) / (2 * Real.pi * Te ^ 3)) *
        Real.exp (-(gaussianQInv εeff) ^ 2 / 2) - (1 - (δ : ℝ) - b) * (1 - εeff) :=
  (hasDerivAt_leadingSuccessBits_Te δ T hTe b εeff).deriv

/-- First-order optimality condition for the exploration window $T_e^* > 0$: the derivative of
`Te ↦ leadingSuccessBits δ T Te b εeff` vanishes at $T_e^*$ if and only if
$$\frac{1}{2}(T + T_e^*)\sqrt{\frac{\delta(1 - \delta)}{2\pi (T_e^*)^3}}
e^{-(Q^{-1}(\epsilon_{\mathrm{eff}}))^2 / 2} = (1 - \delta - b)(1 - \epsilon_{\mathrm{eff}}).$$ -/
theorem deriv_leadingSuccessBits_Te_eq_zero_iff (δ : unitInterval) (T : ℝ) {Te_star : ℝ}
    (hTe : 0 < Te_star) (b εeff : ℝ) :
    deriv (fun x ↦ leadingSuccessBits δ T x b εeff) Te_star = 0 ↔
      (1 / 2 : ℝ) * (T + Te_star) *
        Real.sqrt ((δ : ℝ) * (1 - (δ : ℝ)) / (2 * Real.pi * Te_star ^ 3)) *
        Real.exp (-(gaussianQInv εeff) ^ 2 / 2) = (1 - (δ : ℝ) - b) * (1 - εeff) := by
  rw [deriv_leadingSuccessBits_Te δ T hTe b εeff, sub_eq_zero]

/-- When $\epsilon_{\mathrm{eff}} = Q\left(b\sqrt{\frac{T_e}{\delta(1 - \delta)}}\right)$ with
$\delta \in (0, 1)$ and $T_e \ge 0$, the Gaussian exponent factor satisfies
$e^{-(Q^{-1}(\epsilon_{\mathrm{eff}}))^2 / 2} = e^{-b^2 T_e / (2\delta(1 - \delta))}$. -/
theorem exp_neg_gaussianQInv_sq_div_two_eq {δ : unitInterval} (hδ0 : 0 < (δ : ℝ))
    (hδ1 : (δ : ℝ) < 1) {Te : ℝ} (hTe : 0 ≤ Te) (b : ℝ) :
    Real.exp (-(gaussianQInv
      (gaussianQ (b * Real.sqrt (Te / ((δ : ℝ) * (1 - (δ : ℝ))))))) ^ 2 / 2) =
      Real.exp (-(b ^ 2 * Te) / (2 * ((δ : ℝ) * (1 - (δ : ℝ))))) := by
  have hvar : 0 < (δ : ℝ) * (1 - (δ : ℝ)) := unitInterval_mul_one_sub_pos hδ0 hδ1
  rw [gaussianQInv_gaussianQ, mul_pow, Real.sq_sqrt (div_nonneg hTe hvar.le)]
  congr 1; field_simp [hvar.ne']

/-- First-order optimality condition for the exploration window $T_e^* > 0$ expressed directly in
terms of the rate backoff $b$ when
$\epsilon_{\mathrm{eff}} = Q\left(b\sqrt{\frac{T_e^*}{\delta(1 - \delta)}}\right)$:
$$\frac{1}{2}(T + T_e^*)\sqrt{\frac{\delta(1 - \delta)}{2\pi (T_e^*)^3}}
e^{-\frac{b^2 T_e^*}{2\delta(1 - \delta)}} = (1 - \delta - b)(1 - \epsilon_{\mathrm{eff}}).$$ -/
theorem deriv_leadingSuccessBits_Te_eq_zero_iff_of_gaussianQ {δ : unitInterval}
    (hδ0 : 0 < (δ : ℝ)) (hδ1 : (δ : ℝ) < 1) (T : ℝ) {Te_star : ℝ} (hTe : 0 < Te_star)
    (b : ℝ) :
    let εeff := gaussianQ (b * Real.sqrt (Te_star / ((δ : ℝ) * (1 - (δ : ℝ)))))
    deriv (fun x ↦ leadingSuccessBits δ T x b εeff) Te_star = 0 ↔
      (1 / 2 : ℝ) * (T + Te_star) *
        Real.sqrt ((δ : ℝ) * (1 - (δ : ℝ)) / (2 * Real.pi * Te_star ^ 3)) *
        Real.exp (-(b ^ 2 * Te_star) / (2 * ((δ : ℝ) * (1 - (δ : ℝ))))) =
        (1 - (δ : ℝ) - b) * (1 - εeff) := by
  intro εeff
  rw [deriv_leadingSuccessBits_Te_eq_zero_iff δ T hTe b εeff,
    exp_neg_gaussianQInv_sq_div_two_eq hδ0 hδ1 hTe.le b]

private lemma strictAntiOn_add_div_mul_sqrt {T : ℝ} (hT : 0 ≤ T) :
    StrictAntiOn (fun x : ℝ ↦ (T + x) / (x * Real.sqrt x)) (Set.Ioi 0) := by
  intro x hx y hy hxy
  dsimp only
  rw [Set.mem_Ioi] at hx hy
  have hsx : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have hsy : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy
  have hs_lt : Real.sqrt x < Real.sqrt y := Real.sqrt_lt_sqrt hx.le hxy
  have hxs_lt : x * Real.sqrt x < y * Real.sqrt y := mul_lt_mul hxy hs_lt.le hsx hy.le
  rw [show (T + x) / (x * Real.sqrt x) = T / (x * Real.sqrt x) + 1 / Real.sqrt x by
      field_simp [hx.ne', hsx.ne'],
    show (T + y) / (y * Real.sqrt y) = T / (y * Real.sqrt y) + 1 / Real.sqrt y by
      field_simp [hy.ne', hsy.ne']]
  have h1 : T / (y * Real.sqrt y) ≤ T / (x * Real.sqrt x) := by
    rcases eq_or_lt_of_le hT with rfl | hT_pos
    · simp
    · exact ((div_lt_div_iff_of_pos_left hT_pos (by positivity) (by positivity)).mpr hxs_lt).le
  linarith [one_div_lt_one_div_of_lt hsx hs_lt]

/-- The derivative `Te ↦ deriv (fun x ↦ leadingSuccessBits δ T x b εeff) Te` is strictly
decreasing on $(0, \infty)$ whenever $\delta \in (0, 1)$ and $T \ge 0$. -/
theorem strictAntiOn_deriv_leadingSuccessBits_Te {δ : unitInterval}
    (hδ0 : 0 < (δ : ℝ)) (hδ1 : (δ : ℝ) < 1) {T : ℝ} (hT : 0 ≤ T) (b εeff : ℝ) :
    StrictAntiOn (fun x ↦ deriv (fun u ↦ leadingSuccessBits δ T u b εeff) x) (Set.Ioi 0) := by
  intro x hx y hy hxy
  dsimp only
  have hx_pos : 0 < x := hx
  have hy_pos : 0 < y := hy
  rw [deriv_leadingSuccessBits_Te δ T hx_pos b εeff,
    deriv_leadingSuccessBits_Te δ T hy_pos b εeff,
    sqrt_var_div_two_pi_mul_cube_eq δ hx_pos.le,
    sqrt_var_div_two_pi_mul_cube_eq δ hy_pos.le]
  set C : ℝ := Real.sqrt ((δ : ℝ) * (1 - (δ : ℝ)) / (2 * Real.pi))
  set E : ℝ := Real.exp (-(gaussianQInv εeff) ^ 2 / 2)
  have hvar : 0 < (δ : ℝ) * (1 - (δ : ℝ)) := unitInterval_mul_one_sub_pos hδ0 hδ1
  have hCE : 0 < (1 / 2 : ℝ) * C * E := by dsimp only [C, E]; positivity
  have hmul := mul_lt_mul_of_pos_left (strictAntiOn_add_div_mul_sqrt hT hx hy hxy) hCE
  linarith [show (1 / 2 : ℝ) * (T + x) * (C / (x * Real.sqrt x)) * E =
      (1 / 2 : ℝ) * C * E * ((T + x) / (x * Real.sqrt x)) by ring,
    show (1 / 2 : ℝ) * (T + y) * (C / (y * Real.sqrt y)) * E =
      (1 / 2 : ℝ) * C * E * ((T + y) / (y * Real.sqrt y)) by ring]

/-- **Strict global maximality of $T_e^*$ on $(0, \infty)$**: if $\delta \in (0, 1)$, $T \ge 0$,
and $T_e^* > 0$ satisfies the first-order optimality equation, then for every $T_e > 0$ with
$T_e \ne T_e^*$,
$$\mathcal{N}(b, \delta, T, T_e) < \mathcal{N}(b, \delta, T, T_e^*).$$ -/
theorem leadingSuccessBits_lt_of_eq_soln {δ : unitInterval}
    (hδ0 : 0 < (δ : ℝ)) (hδ1 : (δ : ℝ) < 1) {T : ℝ} (hT : 0 ≤ T)
    {Te_star Te : ℝ} (hTe_star : 0 < Te_star) (hTe : 0 < Te) (hne : Te ≠ Te_star)
    {b εeff : ℝ}
    (hsoln : (1 / 2 : ℝ) * (T + Te_star) *
      Real.sqrt ((δ : ℝ) * (1 - (δ : ℝ)) / (2 * Real.pi * Te_star ^ 3)) *
      Real.exp (-(gaussianQInv εeff) ^ 2 / 2) = (1 - (δ : ℝ) - b) * (1 - εeff)) :
    leadingSuccessBits δ T Te b εeff < leadingSuccessBits δ T Te_star b εeff := by
  let f : ℝ → ℝ := fun x ↦ leadingSuccessBits δ T x b εeff
  have hf_zero : deriv f Te_star = 0 :=
    (deriv_leadingSuccessBits_Te_eq_zero_iff δ T hTe_star b εeff).mpr hsoln
  have hanti := strictAntiOn_deriv_leadingSuccessBits_Te hδ0 hδ1 hT b εeff
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hcont : ContinuousOn f (Set.Icc Te Te_star) := fun x hx ↦
      (hasDerivAt_leadingSuccessBits_Te δ T (hTe.trans_le hx.1) b εeff)
        |>.continuousAt.continuousWithinAt
    have hmono : StrictMonoOn f (Set.Icc Te Te_star) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc Te Te_star) hcont fun x hx ↦ ?_
      rw [interior_Icc] at hx; rw [← hf_zero]; exact hanti (hTe.trans hx.1) hTe_star hx.2
    exact hmono ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hlt
  · have hcont : ContinuousOn f (Set.Icc Te_star Te) := fun x hx ↦
      (hasDerivAt_leadingSuccessBits_Te δ T (hTe_star.trans_le hx.1) b εeff)
        |>.continuousAt.continuousWithinAt
    have hdec : StrictAntiOn f (Set.Icc Te_star Te) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc Te_star Te) hcont fun x hx ↦ ?_
      rw [interior_Icc] at hx; rw [← hf_zero]; exact hanti hTe_star (hTe_star.trans hx.1) hx.1
    exact hdec ⟨le_rfl, hgt.le⟩ ⟨hgt.le, le_rfl⟩ hgt

/-- **Global maximality of $T_e^*$ on $(0, \infty)$**: for every $T_e > 0$,
$\mathcal{N}(b, \delta, T, T_e) \le \mathcal{N}(b, \delta, T, T_e^*)$. -/
theorem leadingSuccessBits_le_of_eq_soln {δ : unitInterval}
    (hδ0 : 0 < (δ : ℝ)) (hδ1 : (δ : ℝ) < 1) {T : ℝ} (hT : 0 ≤ T)
    {Te_star Te : ℝ} (hTe_star : 0 < Te_star) (hTe : 0 < Te) {b εeff : ℝ}
    (hsoln : (1 / 2 : ℝ) * (T + Te_star) *
      Real.sqrt ((δ : ℝ) * (1 - (δ : ℝ)) / (2 * Real.pi * Te_star ^ 3)) *
      Real.exp (-(gaussianQInv εeff) ^ 2 / 2) = (1 - (δ : ℝ) - b) * (1 - εeff)) :
    leadingSuccessBits δ T Te b εeff ≤ leadingSuccessBits δ T Te_star b εeff := by
  rcases eq_or_ne Te Te_star with rfl | hne
  · exact le_rfl
  · exact (leadingSuccessBits_lt_of_eq_soln hδ0 hδ1 hT hTe_star hTe hne hsoln).le

/-- **Existence and uniqueness of the optimal exploration window $T_e^* \in (0, T)$**: whenever
$\delta \in (0, 1)$, $b < 1 - \delta$, $\epsilon_{\mathrm{eff}} \in (0, 1)$, and the horizon
$T > 0$ satisfies
$\sqrt{\frac{\delta(1 - \delta)}{2\pi T}} e^{-(Q^{-1}(\epsilon_{\mathrm{eff}}))^2 / 2} <
(1 - \delta - b)(1 - \epsilon_{\mathrm{eff}})$, there exists a unique $T_e^* \in (0, T)$ solving
the first-order optimality equation. -/
theorem existsUnique_optimal_Te_in_Ioo {δ : unitInterval}
    (hδ0 : 0 < (δ : ℝ)) (hδ1 : (δ : ℝ) < 1) {T : ℝ} (hT : 0 < T)
    {b εeff : ℝ} (hb : b < 1 - (δ : ℝ)) (hε : εeff ∈ Set.Ioo (0 : ℝ) 1)
    (hT_large :
      Real.sqrt ((δ : ℝ) * (1 - (δ : ℝ)) / (2 * Real.pi * T)) *
        Real.exp (-(gaussianQInv εeff) ^ 2 / 2) <
        (1 - (δ : ℝ) - b) * (1 - εeff)) :
    ∃! Te_star : ℝ, Te_star ∈ Set.Ioo 0 T ∧
      (1 / 2 : ℝ) * (T + Te_star) *
        Real.sqrt ((δ : ℝ) * (1 - (δ : ℝ)) / (2 * Real.pi * Te_star ^ 3)) *
        Real.exp (-(gaussianQInv εeff) ^ 2 / 2) = (1 - (δ : ℝ) - b) * (1 - εeff) := by
  set A : ℝ := (1 - (δ : ℝ) - b) * (1 - εeff)
  set C : ℝ := Real.sqrt ((δ : ℝ) * (1 - (δ : ℝ)) / (2 * Real.pi))
  set E : ℝ := Real.exp (-(gaussianQInv εeff) ^ 2 / 2)
  have hA_pos : 0 < A := mul_pos (sub_pos.mpr hb) (sub_pos.mpr hε.2)
  have hvar : 0 < (δ : ℝ) * (1 - (δ : ℝ)) := unitInterval_mul_one_sub_pos hδ0 hδ1
  have hC_pos : 0 < C := Real.sqrt_pos.mpr (div_pos hvar (by positivity))
  have hE_pos : 0 < E := Real.exp_pos _
  let g : ℝ → ℝ := fun x ↦
    (1 / 2 : ℝ) * (T + x) *
      Real.sqrt ((δ : ℝ) * (1 - (δ : ℝ)) / (2 * Real.pi * x ^ 3)) * E
  have hg_eq : ∀ {x : ℝ}, 0 < x → g x = (1 / 2 : ℝ) * C * E * ((T + x) / (x * Real.sqrt x)) := by
    intro x hx; dsimp only [g]; rw [sqrt_var_div_two_pi_mul_cube_eq δ hx.le]; ring
  have hg_T : g T < A := by
    have hsT : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT
    rw [hg_eq hT, show (1 / 2 : ℝ) * C * E * ((T + T) / (T * Real.sqrt T)) =
        Real.sqrt ((δ : ℝ) * (1 - (δ : ℝ)) / (2 * Real.pi * T)) * E by
      rw [sqrt_var_div_two_pi_mul_eq]; field_simp [hT.ne', hsT.ne']; ring]
    exact hT_large
  set x₀ : ℝ := min (T / 2) ((C * E / (2 * A)) ^ 2)
  have hx₀_pos : 0 < x₀ := by positivity
  have hx₀_lt_T : x₀ < T := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hT)
  have hg_x₀ : A < g x₀ := by
    rw [hg_eq hx₀_pos]
    have hsx₀ : 0 < Real.sqrt x₀ := Real.sqrt_pos.mpr hx₀_pos
    have hsx₀_le : Real.sqrt x₀ ≤ C * E / (2 * A) :=
      (Real.sqrt_le_sqrt (min_le_right _ _)).trans_eq (Real.sqrt_sq (by positivity))
    have h1 : A ≤ (1 / 2 : ℝ) * C * E * (1 / Real.sqrt x₀) := by
      rw [mul_one_div, le_div_iff₀ hsx₀]
      have h2 := mul_le_mul_of_nonneg_left hsx₀_le hA_pos.le
      linarith [div_mul_cancel₀ (C * E) (by positivity : 2 * A ≠ 0)]
    refine h1.trans_lt (mul_lt_mul_of_pos_left ?_ (by positivity))
    rw [show (T + x₀) / (x₀ * Real.sqrt x₀) = T / (x₀ * Real.sqrt x₀) + 1 / Real.sqrt x₀ by
      field_simp [hx₀_pos.ne', hsx₀.ne']]
    linarith [show 0 < T / (x₀ * Real.sqrt x₀) by positivity]
  have hg_cont : ContinuousOn g (Set.Icc x₀ T) := fun x hx ↦ by
    have hx_pos : 0 < x := hx₀_pos.trans_le hx.1
    refine (((by fun_prop : ContinuousAt (fun u : ℝ ↦ (1 / 2 : ℝ) * (T + u)) x).mul ?_).mul
      continuousAt_const).continuousWithinAt
    exact (continuousAt_const.div (by fun_prop) (by positivity)).sqrt
  obtain ⟨Te_star, hTe_mem, hTe_eq⟩ :=
    intermediate_value_Icc' hx₀_lt_T.le hg_cont ⟨hg_T.le, hg_x₀.le⟩
  have hTe_Ioo : Te_star ∈ Set.Ioo 0 T :=
    ⟨hx₀_pos.trans (lt_of_le_of_ne hTe_mem.1 fun h ↦ hg_x₀.ne' (h ▸ hTe_eq)),
      lt_of_le_of_ne hTe_mem.2 fun h ↦ hg_T.ne (h ▸ hTe_eq)⟩
  refine ⟨Te_star, ⟨hTe_Ioo, hTe_eq⟩, ?_⟩
  rintro y ⟨hy_Ioo, hy_eq⟩
  have hanti : StrictAntiOn g (Set.Ioi 0) := fun u hu v hv huv ↦ by
    rw [hg_eq hu, hg_eq hv]
    exact mul_lt_mul_of_pos_left (strictAntiOn_add_div_mul_sqrt hT.le hu hv huv) (by positivity)
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (hanti hy_Ioo.1 hTe_Ioo.1 hlt).ne' (hy_eq.trans hTe_eq.symm)
  · exact (hanti hTe_Ioo.1 hy_Ioo.1 hgt).ne' (hTe_eq.trans hy_eq.symm)

private lemma rpow_three_halves_eq_mul_sqrt {x : ℝ} (hx : 0 < x) :
    x ^ (3 / 2 : ℝ) = x * Real.sqrt x := by
  rw [← sqrt_cube_eq_mul_sqrt hx.le, Real.sqrt_eq_rpow, ← Real.rpow_natCast x 3,
    ← Real.rpow_mul hx.le]
  norm_num

/-- **Explicit two-sided $\Theta(T^{2/3})$ scaling bounds for $T_e^*$**: every solution
$T_e^* \in (0, T)$ to the first-order optimality equation satisfies
$$\left(\frac{B}{2A}\right)^{2/3} T^{2/3} < T_e^* < \left(\frac{B}{A}\right)^{2/3} T^{2/3},$$
where $A = (1 - \delta - b)(1 - \epsilon_{\mathrm{eff}})$ and
$B = \sqrt{\frac{\delta(1 - \delta)}{2\pi}} e^{-(Q^{-1}(\epsilon_{\mathrm{eff}}))^2 / 2}$. -/
theorem optimal_Te_two_sided_rpow_bounds {δ : unitInterval}
    (hδ0 : 0 < (δ : ℝ)) (hδ1 : (δ : ℝ) < 1) {T Te_star b εeff : ℝ}
    (hTe_mem : Te_star ∈ Set.Ioo 0 T) (hb : b < 1 - (δ : ℝ))
    (hε : εeff ∈ Set.Ioo (0 : ℝ) 1)
    (hsoln : (1 / 2 : ℝ) * (T + Te_star) *
      Real.sqrt ((δ : ℝ) * (1 - (δ : ℝ)) / (2 * Real.pi * Te_star ^ 3)) *
      Real.exp (-(gaussianQInv εeff) ^ 2 / 2) = (1 - (δ : ℝ) - b) * (1 - εeff)) :
    let A := (1 - (δ : ℝ) - b) * (1 - εeff)
    let B := Real.sqrt ((δ : ℝ) * (1 - (δ : ℝ)) / (2 * Real.pi)) *
      Real.exp (-(gaussianQInv εeff) ^ 2 / 2)
    (B / (2 * A)) ^ (2 / 3 : ℝ) * T ^ (2 / 3 : ℝ) < Te_star ∧
      Te_star < (B / A) ^ (2 / 3 : ℝ) * T ^ (2 / 3 : ℝ) := by
  intro A B
  have hTe_pos : 0 < Te_star := hTe_mem.1
  have hTe_lt : Te_star < T := hTe_mem.2
  have hT_pos : 0 < T := hTe_pos.trans hTe_lt
  have hA_pos : 0 < A := mul_pos (sub_pos.mpr hb) (sub_pos.mpr hε.2)
  have hvar : 0 < (δ : ℝ) * (1 - (δ : ℝ)) := unitInterval_mul_one_sub_pos hδ0 hδ1
  have hB_pos : 0 < B :=
    mul_pos (Real.sqrt_pos.mpr (div_pos hvar (by positivity))) (Real.exp_pos _)
  have hpow_pos : 0 < Te_star ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hTe_pos _
  have hsoln' : Te_star ^ (3 / 2 : ℝ) = B / (2 * A) * (T + Te_star) := by
    have h1 := hsoln
    rw [sqrt_var_div_two_pi_mul_cube_eq δ hTe_pos.le,
      ← rpow_three_halves_eq_mul_sqrt hTe_pos] at h1
    have h2 : (1 / 2 : ℝ) * (T + Te_star) * B / Te_star ^ (3 / 2 : ℝ) = A := by
      dsimp only [B, A]
      linarith [show (1 / 2 : ℝ) * (T + Te_star) *
          (Real.sqrt ((δ : ℝ) * (1 - (δ : ℝ)) / (2 * Real.pi)) / Te_star ^ (3 / 2 : ℝ)) *
          Real.exp (-(gaussianQInv εeff) ^ 2 / 2) =
        (1 / 2 : ℝ) * (T + Te_star) * B / Te_star ^ (3 / 2 : ℝ) by ring]
    rw [div_eq_iff hpow_pos.ne'] at h2
    rw [div_mul_eq_mul_div, eq_div_iff (by positivity : 2 * A ≠ 0)]
    linarith
  have hlb_32 : B / (2 * A) * T < Te_star ^ (3 / 2 : ℝ) := by
    rw [hsoln']; exact mul_lt_mul_of_pos_left (by linarith) (by positivity)
  have hub_32 : Te_star ^ (3 / 2 : ℝ) < B / A * T := by
    rw [hsoln']
    calc B / (2 * A) * (T + Te_star) < B / (2 * A) * (2 * T) :=
          mul_lt_mul_of_pos_left (by linarith) (by positivity)
      _ = B / A * T := by field_simp [hA_pos.ne']
  have h_cancel : (Te_star ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) = Te_star := by
    rw [← Real.rpow_mul hTe_pos.le]; norm_num
  constructor
  · have h := Real.rpow_lt_rpow (by positivity) hlb_32 (by norm_num : (0 : ℝ) < 2 / 3)
    rwa [Real.mul_rpow (by positivity) hT_pos.le, h_cancel] at h
  · have h := Real.rpow_lt_rpow hpow_pos.le hub_32 (by norm_num : (0 : ℝ) < 2 / 3)
    rwa [Real.mul_rpow (by positivity) hT_pos.le, h_cancel] at h

/-- Under the asymptotic stationarity condition
$\frac{1}{2} T \sqrt{\frac{\delta(1 - \delta)}{2\pi (T_e^*)^3}}
e^{-(Q^{-1}(\epsilon_{\mathrm{eff}}))^2 / 2} = (1 - \delta - b)(1 - \epsilon_{\mathrm{eff}})$,
the leading-order throughput satisfies
$$\mathcal{N}(b, \delta, T, T_e^*) =
(T - T_e^*)(1 - \delta - b)(1 - \epsilon_{\mathrm{eff}})\left(1 - \frac{2 T_e^*}{T}\right).$$ -/
theorem leadingSuccessBits_eq_of_asymptotic_soln_sub (δ : unitInterval) {T Te_star : ℝ}
    (hT : 0 < T) (hTe : 0 < Te_star) (b εeff : ℝ)
    (hasymp : (1 / 2 : ℝ) * T *
      Real.sqrt ((δ : ℝ) * (1 - (δ : ℝ)) / (2 * Real.pi * Te_star ^ 3)) *
      Real.exp (-(gaussianQInv εeff) ^ 2 / 2) = (1 - (δ : ℝ) - b) * (1 - εeff)) :
    leadingSuccessBits δ T Te_star b εeff =
      (T - Te_star) * (1 - (δ : ℝ) - b) * (1 - εeff) * (1 - 2 * Te_star / T) := by
  have hs_pos : 0 < Real.sqrt Te_star := Real.sqrt_pos.mpr hTe
  have hrel :
      Real.sqrt ((δ : ℝ) * (1 - (δ : ℝ)) / (2 * Real.pi * Te_star)) *
        Real.exp (-(gaussianQInv εeff) ^ 2 / 2) =
        (2 * Te_star / T) * ((1 - (δ : ℝ) - b) * (1 - εeff)) := by
    rw [← hasymp, sqrt_var_div_two_pi_mul_eq, sqrt_var_div_two_pi_mul_cube_eq δ hTe.le]
    field_simp [hT.ne', hTe.ne', hs_pos.ne']
  rw [leadingSuccessBits_def, leadingThroughputFs_def, hrel]; ring

/-- Common-denominator form of the leading-order throughput under the asymptotic stationarity
condition:
$$\mathcal{N}(b, \delta, T, T_e^*) =
(T - T_e^*)\frac{T - 2 T_e^*}{T}(1 - \delta - b)(1 - \epsilon_{\mathrm{eff}}).$$ -/
theorem leadingSuccessBits_eq_of_asymptotic_soln (δ : unitInterval) {T Te_star : ℝ}
    (hT : 0 < T) (hTe : 0 < Te_star) (b εeff : ℝ)
    (hasymp : (1 / 2 : ℝ) * T *
      Real.sqrt ((δ : ℝ) * (1 - (δ : ℝ)) / (2 * Real.pi * Te_star ^ 3)) *
      Real.exp (-(gaussianQInv εeff) ^ 2 / 2) = (1 - (δ : ℝ) - b) * (1 - εeff)) :
    leadingSuccessBits δ T Te_star b εeff =
      (T - Te_star) * ((T - 2 * Te_star) / T) * (1 - (δ : ℝ) - b) * (1 - εeff) := by
  rw [leadingSuccessBits_eq_of_asymptotic_soln_sub δ hT hTe b εeff hasymp,
    show 1 - 2 * Te_star / T = (T - 2 * Te_star) / T by rw [sub_div, div_self hT.ne']]
  ring

/-- Dropping the nonnegative $2(T_e^*)^2 / T$ term yields the lower bound
$$(T - 3 T_e^*)(1 - \delta - b)(1 - \epsilon_{\mathrm{eff}}) \le
\mathcal{N}(b, \delta, T, T_e^*)$$
whenever $b \le 1 - \delta$ and $\epsilon_{\mathrm{eff}} \in (0, 1)$. -/
theorem leadingSuccessBits_ge_sub_three_mul_of_asymptotic_soln (δ : unitInterval)
    {T Te_star : ℝ} (hT : 0 < T) (hTe : 0 < Te_star) {b εeff : ℝ}
    (hb : b ≤ 1 - (δ : ℝ)) (hε : εeff ∈ Set.Ioo (0 : ℝ) 1)
    (hasymp : (1 / 2 : ℝ) * T *
      Real.sqrt ((δ : ℝ) * (1 - (δ : ℝ)) / (2 * Real.pi * Te_star ^ 3)) *
      Real.exp (-(gaussianQInv εeff) ^ 2 / 2) = (1 - (δ : ℝ) - b) * (1 - εeff)) :
    (T - 3 * Te_star) * (1 - (δ : ℝ) - b) * (1 - εeff) ≤
      leadingSuccessBits δ T Te_star b εeff := by
  rw [leadingSuccessBits_eq_of_asymptotic_soln δ hT hTe b εeff hasymp]
  have hfactor : T - 3 * Te_star ≤ (T - Te_star) * ((T - 2 * Te_star) / T) := by
    rw [← mul_div_assoc, le_div_iff₀ hT]; nlinarith [sq_nonneg Te_star]
  have hnonneg : 0 ≤ (1 - (δ : ℝ) - b) * (1 - εeff) :=
    mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hε.2.le)
  nlinarith

/-- Specialization of `leadingSuccessBits_ge_sub_three_mul_of_asymptotic_soln` to
$b = \mathrm{windowBackoff}\;\delta\;T_e^*\;\epsilon_{\mathrm{eff}}$. -/
theorem leadingSuccessBits_ge_sub_three_mul_of_asymptotic_soln_windowBackoff (δ : unitInterval)
    {T : ℝ} {Te_star : ℕ} (hT : 0 < T) (hTe : 0 < Te_star) {εeff : ℝ}
    (hb : windowBackoff δ Te_star εeff ≤ 1 - (δ : ℝ)) (hε : εeff ∈ Set.Ioo (0 : ℝ) 1)
    (hasymp : (1 / 2 : ℝ) * T *
      Real.sqrt ((δ : ℝ) * (1 - (δ : ℝ)) / (2 * Real.pi * (Te_star : ℝ) ^ 3)) *
      Real.exp (-(gaussianQInv εeff) ^ 2 / 2) =
      (1 - (δ : ℝ) - windowBackoff δ Te_star εeff) * (1 - εeff)) :
    (T - 3 * (Te_star : ℝ)) *
      (1 - (δ : ℝ) - Real.sqrt ((δ : ℝ) * (1 - (δ : ℝ)) / (Te_star : ℝ)) * gaussianQInv εeff) *
      (1 - εeff) ≤
      leadingSuccessBits δ T (Te_star : ℝ) (windowBackoff δ Te_star εeff) εeff := by
  rw [← windowBackoff_def]
  exact leadingSuccessBits_ge_sub_three_mul_of_asymptotic_soln δ hT
    (Nat.cast_pos.mpr hTe) hb hε hasymp

/-- Under the asymptotic stationarity condition with
$b = \sqrt{\frac{\delta(1 - \delta)}{T_e^*}} Q^{-1}(\epsilon_{\mathrm{eff}}) \le 1 - \delta$ and
$\epsilon_{\mathrm{eff}} \in (0, 1/2]$, the strategy regret against the leading-order oracle
throughput $T(1 - \delta)(1 - \epsilon_{\mathrm{eff}})$ satisfies
$$\mathcal{R}(\epsilon_{\mathrm{eff}}) \le
(1 - \epsilon_{\mathrm{eff}})\left(T \sqrt{\frac{\delta(1 - \delta)}{T_e^*}}
Q^{-1}(\epsilon_{\mathrm{eff}}) + 3 T_e^* (1 - \delta)\right).$$ -/
theorem strategyRegret_le_of_asymptotic_soln (δ : unitInterval) {T Te_star εeff : ℝ}
    (hT : 0 < T) (hTe : 0 < Te_star) (hε0 : 0 < εeff) (hε_half : εeff ≤ 1 / 2)
    (hb_le : Real.sqrt ((δ : ℝ) * (1 - (δ : ℝ)) / Te_star) * gaussianQInv εeff ≤ 1 - (δ : ℝ))
    (hasymp : (1 / 2 : ℝ) * T *
      Real.sqrt ((δ : ℝ) * (1 - (δ : ℝ)) / (2 * Real.pi * Te_star ^ 3)) *
      Real.exp (-(gaussianQInv εeff) ^ 2 / 2) =
      (1 - (δ : ℝ) - Real.sqrt ((δ : ℝ) * (1 - (δ : ℝ)) / Te_star) * gaussianQInv εeff) *
        (1 - εeff)) :
    let b := Real.sqrt ((δ : ℝ) * (1 - (δ : ℝ)) / Te_star) * gaussianQInv εeff
    strategyRegret (T * (1 - (δ : ℝ)) * (1 - εeff))
      (leadingSuccessBits δ T Te_star b εeff) ≤
      (1 - εeff) *
        (T * Real.sqrt ((δ : ℝ) * (1 - (δ : ℝ)) / Te_star) * gaussianQInv εeff +
          3 * Te_star * (1 - (δ : ℝ))) := by
  intro b
  rw [strategyRegret_def]
  have hε1 : 0 ≤ 1 - εeff := by linarith
  have hlb := leadingSuccessBits_ge_sub_three_mul_of_asymptotic_soln δ hT hTe hb_le
    ⟨hε0, by linarith⟩ hasymp
  have hb_nonneg : 0 ≤ b :=
    mul_nonneg (Real.sqrt_nonneg _) (gaussianQInv_nonneg_of_le_half hε0 hε_half)
  have h1 : 0 ≤ 3 * Te_star * b * (1 - εeff) := by positivity
  dsimp only [b] at hlb h1 ⊢
  linarith

/-- When $c_1 T^{2/3} \le T_e^* \le c_2 T^{2/3}$ ($0 < c_1 \le c_2$), the regret upper bound from
`strategyRegret_le_of_asymptotic_soln` is $O(T^{2/3})$ with explicit constant
$(1 - \epsilon_{\mathrm{eff}})\left(\sqrt{\frac{\delta(1 - \delta)}{c_1}}
Q^{-1}(\epsilon_{\mathrm{eff}}) + 3 c_2 (1 - \delta)\right) T^{2/3}$. -/
theorem strategyRegret_le_rpow_two_thirds_of_asymptotic_soln (δ : unitInterval)
    {T Te_star εeff c₁ c₂ : ℝ} (hT : 0 < T) (hc₁ : 0 < c₁)
    (hTe_lb : c₁ * T ^ (2 / 3 : ℝ) ≤ Te_star) (hTe_ub : Te_star ≤ c₂ * T ^ (2 / 3 : ℝ))
    (hε0 : 0 < εeff) (hε_half : εeff ≤ 1 / 2)
    (hb_le : Real.sqrt ((δ : ℝ) * (1 - (δ : ℝ)) / Te_star) * gaussianQInv εeff ≤ 1 - (δ : ℝ))
    (hasymp : (1 / 2 : ℝ) * T *
      Real.sqrt ((δ : ℝ) * (1 - (δ : ℝ)) / (2 * Real.pi * Te_star ^ 3)) *
      Real.exp (-(gaussianQInv εeff) ^ 2 / 2) =
      (1 - (δ : ℝ) - Real.sqrt ((δ : ℝ) * (1 - (δ : ℝ)) / Te_star) * gaussianQInv εeff) *
        (1 - εeff)) :
    let b := Real.sqrt ((δ : ℝ) * (1 - (δ : ℝ)) / Te_star) * gaussianQInv εeff
    strategyRegret (T * (1 - (δ : ℝ)) * (1 - εeff))
      (leadingSuccessBits δ T Te_star b εeff) ≤
      (1 - εeff) *
        (Real.sqrt ((δ : ℝ) * (1 - (δ : ℝ)) / c₁) * gaussianQInv εeff +
          3 * c₂ * (1 - (δ : ℝ))) *
        T ^ (2 / 3 : ℝ) := by
  intro b
  have hT23 : 0 < T ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hT _
  have hTe_pos : 0 < Te_star := lt_of_lt_of_le (mul_pos hc₁ hT23) hTe_lb
  refine (strategyRegret_le_of_asymptotic_soln δ hT hTe_pos hε0 hε_half hb_le hasymp).trans ?_
  have hvar : 0 ≤ (δ : ℝ) * (1 - (δ : ℝ)) := unitInterval_mul_one_sub_nonneg δ
  have hq_nonneg : 0 ≤ gaussianQInv εeff := gaussianQInv_nonneg_of_le_half hε0 hε_half
  have h1_sub_δ : 0 ≤ 1 - (δ : ℝ) := sub_nonneg.mpr δ.2.2
  have hε1 : 0 ≤ 1 - εeff := by linarith
  have hsqrt_T23 : Real.sqrt (T ^ (2 / 3 : ℝ)) = T ^ (1 / 3 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hT.le]; norm_num
  have hT_split : T / T ^ (1 / 3 : ℝ) = T ^ (2 / 3 : ℝ) := by
    rw [div_eq_iff (Real.rpow_pos_of_pos hT _).ne', ← Real.rpow_add hT]; norm_num
  have hterm1 :
      T * Real.sqrt ((δ : ℝ) * (1 - (δ : ℝ)) / Te_star) ≤
        Real.sqrt ((δ : ℝ) * (1 - (δ : ℝ)) / c₁) * T ^ (2 / 3 : ℝ) := by
    have hdiv_le : (δ : ℝ) * (1 - (δ : ℝ)) / Te_star ≤
        (δ : ℝ) * (1 - (δ : ℝ)) / (c₁ * T ^ (2 / 3 : ℝ)) :=
      div_le_div_of_nonneg_left hvar (mul_pos hc₁ hT23) hTe_lb
    calc T * Real.sqrt ((δ : ℝ) * (1 - (δ : ℝ)) / Te_star)
        ≤ T * Real.sqrt ((δ : ℝ) * (1 - (δ : ℝ)) / (c₁ * T ^ (2 / 3 : ℝ))) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hdiv_le) hT.le
      _ = Real.sqrt ((δ : ℝ) * (1 - (δ : ℝ)) / c₁) * (T / T ^ (1 / 3 : ℝ)) := by
          rw [← div_div, Real.sqrt_div (div_nonneg hvar hc₁.le), hsqrt_T23]; ring
      _ = Real.sqrt ((δ : ℝ) * (1 - (δ : ℝ)) / c₁) * T ^ (2 / 3 : ℝ) := by rw [hT_split]
  have hterm1' := mul_le_mul_of_nonneg_right hterm1 hq_nonneg
  have hterm2 : 3 * Te_star * (1 - (δ : ℝ)) ≤ 3 * c₂ * (1 - (δ : ℝ)) * T ^ (2 / 3 : ℝ) := by
    nlinarith
  nlinarith

/-! ### 2. Fixed-$\epsilon_{\mathrm{eff}}$ Coupled Optimization of $T_e^{**}$ and
$\Theta(T^{2/3})$ Oracle Regret -/

private lemma sqrt_var_div_cube_eq (δ : unitInterval) {x : ℝ} (hx : 0 ≤ x) :
    Real.sqrt ((δ : ℝ) * (1 - (δ : ℝ)) / x ^ 3) =
      Real.sqrt ((δ : ℝ) * (1 - (δ : ℝ))) / (x * Real.sqrt x) := by
  rw [Real.sqrt_div (unitInterval_mul_one_sub_nonneg δ), sqrt_cube_eq_mul_sqrt hx]

private lemma sqrt_rpow_two_thirds {x : ℝ} (hx : 0 ≤ x) :
    Real.sqrt (x ^ (2 / 3 : ℝ)) = x ^ (1 / 3 : ℝ) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx]; norm_num

private lemma div_rpow_one_third {x : ℝ} (hx : 0 < x) :
    x / x ^ (1 / 3 : ℝ) = x ^ (2 / 3 : ℝ) := by
  rw [div_eq_iff (Real.rpow_pos_of_pos hx _).ne', ← Real.rpow_add hx]; norm_num

private lemma strategyRegret_leadingSuccessBitsOfErr_eq (δ : unitInterval) (T Te εeff : ℝ) :
    strategyRegret (T * (1 - (δ : ℝ)) * (1 - εeff)) (leadingSuccessBitsOfErr δ T Te εeff) =
      Te * ((1 - (δ : ℝ)) * (1 - εeff)) +
        (T - Te) * (Real.sqrt ((δ : ℝ) * (1 - (δ : ℝ))) * gaussianPenaltyFactor εeff) /
          Real.sqrt Te := by
  rw [strategyRegret_def, leadingSuccessBitsOfErr_eq_mul_sub_gaussianPenaltyFactor,
    Real.sqrt_div (unitInterval_mul_one_sub_nonneg δ)]
  ring

private lemma exists_abs_oracleSuccessBits_sub_cap_le_mul_sqrt {δ : unitInterval}
    (hδ0 : 0 < (δ : ℝ)) (hδ1 : (δ : ℝ) < 1) {εeff : ℝ} (hε : εeff ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ K > 0, ∀ T : ℕ, 1 ≤ T →
      |oracleSuccessBits δ T εeff - (T : ℝ) * (1 - (δ : ℝ)) * (1 - εeff)| ≤
        K * Real.sqrt (T : ℝ) := by
  obtain ⟨C, hC_pos, hC⟩ :=
    exists_abs_oracleSuccessBits_sub_capacityOracleBits_le hδ0 hδ1 hε.1 hε.2
  set s : ℝ := Real.sqrt ((δ : ℝ) * (1 - (δ : ℝ)))
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (unitInterval_mul_one_sub_pos hδ0 hδ1)
  have h1ε : 0 < 1 - εeff := sub_pos.mpr hε.2
  refine ⟨C + s * |gaussianQInv εeff| * (1 - εeff), by positivity, fun T hT ↦ ?_⟩
  have hT_ge1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have h1 := hC T hT
  rw [capacityOracleBits_def, show (T : ℝ) * (δ : ℝ) * (1 - (δ : ℝ)) =
      (T : ℝ) * ((δ : ℝ) * (1 - (δ : ℝ))) by ring, Real.sqrt_mul (by linarith)] at h1
  have hq : |Real.sqrt (T : ℝ) * s * gaussianQInv εeff * (1 - εeff)| =
      Real.sqrt (T : ℝ) * s * |gaussianQInv εeff| * (1 - εeff) := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
      abs_of_pos hs_pos, abs_of_pos h1ε]
  have hC_le : C ≤ C * Real.sqrt (T : ℝ) :=
    le_mul_of_one_le_right hC_pos.le (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hT_ge1)
  obtain ⟨hl, hr⟩ := abs_le.mp h1
  obtain ⟨hql, hqr⟩ := abs_le.mp (le_of_eq hq)
  rw [abs_le]; constructor <;> linarith

/-- Exact derivative of the fixed-$\epsilon_{\mathrm{eff}}$ coupled leading-order throughput
`Te ↦ leadingSuccessBitsOfErr δ T Te εeff` on $(0, \infty)$. -/
theorem hasDerivAt_leadingSuccessBitsOfErr_Te (δ : unitInterval) (T : ℝ) {Te : ℝ} (hTe : 0 < Te)
    (εeff : ℝ) :
    HasDerivAt (fun x ↦ leadingSuccessBitsOfErr δ T x εeff)
      ((1 / 2 : ℝ) * (T + Te) * Real.sqrt ((δ : ℝ) * (1 - (δ : ℝ)) / Te ^ 3) *
        gaussianPenaltyFactor εeff - (1 - (δ : ℝ)) * (1 - εeff)) Te := by
  set S : ℝ := Real.sqrt ((δ : ℝ) * (1 - (δ : ℝ)))
  set P : ℝ := gaussianPenaltyFactor εeff
  set A : ℝ := (1 - (δ : ℝ)) * (1 - εeff)
  have hs_pos : 0 < Real.sqrt Te := Real.sqrt_pos.mpr hTe
  have hd_fac : HasDerivAt (fun x ↦ A - S / Real.sqrt x * P)
      ((1 / 2 : ℝ) * (S / (Te * Real.sqrt Te)) * P) Te := by
    have hd_div := (hasDerivAt_const Te S).fun_div (Real.hasDerivAt_sqrt hTe.ne') hs_pos.ne'
    refine ((hasDerivAt_const Te A).fun_sub (hd_div.mul_const P)).congr_deriv ?_
    rw [Real.sq_sqrt hTe.le]; field_simp [hTe.ne', hs_pos.ne']; ring
  have hd_prod : HasDerivAt (fun x ↦ (T - x) * (A - S / Real.sqrt x * P))
      ((1 / 2 : ℝ) * (T + Te) * Real.sqrt ((δ : ℝ) * (1 - (δ : ℝ)) / Te ^ 3) * P - A) Te := by
    refine (((hasDerivAt_const Te T).fun_sub (hasDerivAt_id' Te)).fun_mul hd_fac).congr_deriv ?_
    dsimp only [S]; rw [sqrt_var_div_cube_eq δ hTe.le]; field_simp [hTe.ne', hs_pos.ne']; ring
  refine hd_prod.congr_of_eventuallyEq ?_
  filter_upwards [eventually_gt_nhds hTe] with x _
  rw [leadingSuccessBitsOfErr_eq_mul_sub_gaussianPenaltyFactor,
    Real.sqrt_div (unitInterval_mul_one_sub_nonneg δ)]

/-- Pointwise `deriv` formula for `Te ↦ leadingSuccessBitsOfErr δ T Te εeff` on $(0, \infty)$. -/
theorem deriv_leadingSuccessBitsOfErr_Te (δ : unitInterval) (T : ℝ) {Te : ℝ} (hTe : 0 < Te)
    (εeff : ℝ) :
    deriv (fun x ↦ leadingSuccessBitsOfErr δ T x εeff) Te =
      (1 / 2 : ℝ) * (T + Te) * Real.sqrt ((δ : ℝ) * (1 - (δ : ℝ)) / Te ^ 3) *
        gaussianPenaltyFactor εeff - (1 - (δ : ℝ)) * (1 - εeff) :=
  (hasDerivAt_leadingSuccessBitsOfErr_Te δ T hTe εeff).deriv

/-- First-order optimality condition for the coupled exploration window $T_e^{**} > 0$. -/
theorem deriv_leadingSuccessBitsOfErr_Te_eq_zero_iff (δ : unitInterval) (T : ℝ) {Te_star : ℝ}
    (hTe : 0 < Te_star) (εeff : ℝ) :
    deriv (fun x ↦ leadingSuccessBitsOfErr δ T x εeff) Te_star = 0 ↔
      (1 / 2 : ℝ) * (T + Te_star) * Real.sqrt ((δ : ℝ) * (1 - (δ : ℝ)) / Te_star ^ 3) *
        gaussianPenaltyFactor εeff = (1 - (δ : ℝ)) * (1 - εeff) := by
  rw [deriv_leadingSuccessBitsOfErr_Te δ T hTe εeff, sub_eq_zero]

/-- The coupled derivative `Te ↦ deriv (fun u ↦ leadingSuccessBitsOfErr δ T u εeff) Te` is
strictly decreasing on $(0, \infty)$ for $\delta \in (0, 1)$, $T \ge 0$, and
$\epsilon_{\mathrm{eff}} \in (0, 1)$. -/
theorem strictAntiOn_deriv_leadingSuccessBitsOfErr_Te {δ : unitInterval}
    (hδ0 : 0 < (δ : ℝ)) (hδ1 : (δ : ℝ) < 1) {T : ℝ} (hT : 0 ≤ T) {εeff : ℝ}
    (hε : εeff ∈ Set.Ioo (0 : ℝ) 1) :
    StrictAntiOn (fun x ↦ deriv (fun u ↦ leadingSuccessBitsOfErr δ T u εeff) x) (Set.Ioi 0) := by
  intro x hx y hy hxy
  dsimp only
  rw [deriv_leadingSuccessBitsOfErr_Te δ T hx εeff, deriv_leadingSuccessBitsOfErr_Te δ T hy εeff,
    sqrt_var_div_cube_eq δ hx.le, sqrt_var_div_cube_eq δ hy.le]
  set S : ℝ := Real.sqrt ((δ : ℝ) * (1 - (δ : ℝ)))
  set P : ℝ := gaussianPenaltyFactor εeff
  have hS : 0 < S := Real.sqrt_pos.mpr (unitInterval_mul_one_sub_pos hδ0 hδ1)
  have hP : 0 < P := gaussianPenaltyFactor_pos hε
  have hmul := mul_lt_mul_of_pos_left (strictAntiOn_add_div_mul_sqrt hT hx hy hxy)
    (by positivity : 0 < (1 / 2 : ℝ) * S * P)
  dsimp only at hmul
  linarith [show (1 / 2 : ℝ) * (T + x) * (S / (x * Real.sqrt x)) * P =
      (1 / 2 : ℝ) * S * P * ((T + x) / (x * Real.sqrt x)) by ring,
    show (1 / 2 : ℝ) * (T + y) * (S / (y * Real.sqrt y)) * P =
      (1 / 2 : ℝ) * S * P * ((T + y) / (y * Real.sqrt y)) by ring]

/-- **Strict global maximality of the coupled optimizer $T_e^{**}$ on $(0, \infty)$**. -/
theorem leadingSuccessBitsOfErr_lt_of_eq_soln {δ : unitInterval}
    (hδ0 : 0 < (δ : ℝ)) (hδ1 : (δ : ℝ) < 1) {T : ℝ} (hT : 0 ≤ T)
    {Te_star Te : ℝ} (hTe_star : 0 < Te_star) (hTe : 0 < Te) (hne : Te ≠ Te_star)
    {εeff : ℝ} (hε : εeff ∈ Set.Ioo (0 : ℝ) 1)
    (hsoln : (1 / 2 : ℝ) * (T + Te_star) *
      Real.sqrt ((δ : ℝ) * (1 - (δ : ℝ)) / Te_star ^ 3) *
      gaussianPenaltyFactor εeff = (1 - (δ : ℝ)) * (1 - εeff)) :
    leadingSuccessBitsOfErr δ T Te εeff < leadingSuccessBitsOfErr δ T Te_star εeff := by
  let f : ℝ → ℝ := fun x ↦ leadingSuccessBitsOfErr δ T x εeff
  have hf_zero : deriv f Te_star = 0 :=
    (deriv_leadingSuccessBitsOfErr_Te_eq_zero_iff δ T hTe_star εeff).mpr hsoln
  have hanti := strictAntiOn_deriv_leadingSuccessBitsOfErr_Te hδ0 hδ1 hT hε
  have hcont_pos : ∀ {a b : ℝ}, 0 < a → ContinuousOn f (Set.Icc a b) := fun ha x hx ↦
    (hasDerivAt_leadingSuccessBitsOfErr_Te δ T (ha.trans_le hx.1) εeff).continuousAt
      |>.continuousWithinAt
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (strictMonoOn_of_deriv_pos (convex_Icc Te Te_star) (hcont_pos hTe) fun x hx ↦ by
      rw [interior_Icc] at hx; rw [← hf_zero]; exact hanti (hTe.trans hx.1) hTe_star hx.2)
      ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hlt
  · exact (strictAntiOn_of_deriv_neg (convex_Icc Te_star Te) (hcont_pos hTe_star) fun x hx ↦ by
      rw [interior_Icc] at hx; rw [← hf_zero]; exact hanti hTe_star (hTe_star.trans hx.1) hx.1)
      ⟨le_rfl, hgt.le⟩ ⟨hgt.le, le_rfl⟩ hgt

/-- **Global maximality of the coupled optimizer $T_e^{**}$ on $(0, \infty)$**. -/
theorem leadingSuccessBitsOfErr_le_of_eq_soln {δ : unitInterval}
    (hδ0 : 0 < (δ : ℝ)) (hδ1 : (δ : ℝ) < 1) {T : ℝ} (hT : 0 ≤ T)
    {Te_star Te : ℝ} (hTe_star : 0 < Te_star) (hTe : 0 < Te)
    {εeff : ℝ} (hε : εeff ∈ Set.Ioo (0 : ℝ) 1)
    (hsoln : (1 / 2 : ℝ) * (T + Te_star) *
      Real.sqrt ((δ : ℝ) * (1 - (δ : ℝ)) / Te_star ^ 3) *
      gaussianPenaltyFactor εeff = (1 - (δ : ℝ)) * (1 - εeff)) :
    leadingSuccessBitsOfErr δ T Te εeff ≤ leadingSuccessBitsOfErr δ T Te_star εeff :=
  (eq_or_ne Te Te_star).elim (fun h ↦ h ▸ le_rfl)
    (fun hne ↦ (leadingSuccessBitsOfErr_lt_of_eq_soln hδ0 hδ1 hT hTe_star hTe hne hε hsoln).le)

/-- **Existence and uniqueness of the coupled optimal exploration window $T_e^{**} \in (0, T)$**. -/
theorem existsUnique_optimal_Te_coupled_in_Ioo {δ : unitInterval}
    (hδ0 : 0 < (δ : ℝ)) (hδ1 : (δ : ℝ) < 1) {T : ℝ} (hT : 0 < T)
    {εeff : ℝ} (hε : εeff ∈ Set.Ioo (0 : ℝ) 1)
    (hT_large :
      Real.sqrt ((δ : ℝ) * (1 - (δ : ℝ)) / T) * gaussianPenaltyFactor εeff <
        (1 - (δ : ℝ)) * (1 - εeff)) :
    ∃! Te_star : ℝ, Te_star ∈ Set.Ioo 0 T ∧
      (1 / 2 : ℝ) * (T + Te_star) *
        Real.sqrt ((δ : ℝ) * (1 - (δ : ℝ)) / Te_star ^ 3) *
        gaussianPenaltyFactor εeff = (1 - (δ : ℝ)) * (1 - εeff) := by
  set A : ℝ := (1 - (δ : ℝ)) * (1 - εeff)
  set S : ℝ := Real.sqrt ((δ : ℝ) * (1 - (δ : ℝ)))
  set P : ℝ := gaussianPenaltyFactor εeff
  have hA_pos : 0 < A := mul_pos (sub_pos.mpr hδ1) (sub_pos.mpr hε.2)
  have hS_pos : 0 < S := Real.sqrt_pos.mpr (unitInterval_mul_one_sub_pos hδ0 hδ1)
  have hP_pos : 0 < P := gaussianPenaltyFactor_pos hε
  let g : ℝ → ℝ := fun x ↦
    (1 / 2 : ℝ) * (T + x) * Real.sqrt ((δ : ℝ) * (1 - (δ : ℝ)) / x ^ 3) * P
  have hg_eq : ∀ {x : ℝ}, 0 < x → g x = (1 / 2 : ℝ) * S * P * ((T + x) / (x * Real.sqrt x)) :=
    fun hx ↦ by dsimp only [g]; rw [sqrt_var_div_cube_eq δ hx.le]; ring
  have hg_T : g T < A := by
    rw [hg_eq hT, show (1 / 2 : ℝ) * S * P * ((T + T) / (T * Real.sqrt T)) =
        Real.sqrt ((δ : ℝ) * (1 - (δ : ℝ)) / T) * P by
      rw [Real.sqrt_div (unitInterval_mul_one_sub_nonneg δ)]
      field_simp [hT.ne', (Real.sqrt_pos.mpr hT).ne']; ring]
    exact hT_large
  set x₀ : ℝ := min (T / 2) ((S * P / (2 * A)) ^ 2)
  have hx₀_pos : 0 < x₀ := by positivity
  have hx₀_lt_T : x₀ < T := (min_le_left _ _).trans_lt (half_lt_self hT)
  have hg_x₀ : A < g x₀ := by
    rw [hg_eq hx₀_pos]
    have hsx₀ : 0 < Real.sqrt x₀ := Real.sqrt_pos.mpr hx₀_pos
    have hsx₀_le : Real.sqrt x₀ ≤ S * P / (2 * A) :=
      (Real.sqrt_le_sqrt (min_le_right _ _)).trans_eq (Real.sqrt_sq (by positivity))
    have h1 : A ≤ (1 / 2 : ℝ) * S * P * (1 / Real.sqrt x₀) := by
      rw [mul_one_div, le_div_iff₀ hsx₀]
      linarith [mul_le_mul_of_nonneg_left hsx₀_le hA_pos.le,
        div_mul_cancel₀ (S * P) (by positivity : 2 * A ≠ 0)]
    refine h1.trans_lt (mul_lt_mul_of_pos_left ?_ (by positivity))
    rw [show (T + x₀) / (x₀ * Real.sqrt x₀) = T / (x₀ * Real.sqrt x₀) + 1 / Real.sqrt x₀ by
      field_simp [hx₀_pos.ne', hsx₀.ne']]
    linarith [show 0 < T / (x₀ * Real.sqrt x₀) by positivity]
  have hg_cont : ContinuousOn g (Set.Icc x₀ T) := fun x hx ↦ by
    have hx_pos : 0 < x := hx₀_pos.trans_le hx.1
    exact (((by fun_prop : ContinuousAt (fun u : ℝ ↦ (1 / 2 : ℝ) * (T + u)) x).mul
      ((continuousAt_const.div (by fun_prop) (by positivity)).sqrt)).mul
      continuousAt_const).continuousWithinAt
  obtain ⟨Te_star, hTe_mem, hTe_eq⟩ :=
    intermediate_value_Icc' hx₀_lt_T.le hg_cont ⟨hg_T.le, hg_x₀.le⟩
  have hTe_Ioo : Te_star ∈ Set.Ioo 0 T :=
    ⟨hx₀_pos.trans (lt_of_le_of_ne hTe_mem.1 fun h ↦ hg_x₀.ne' (h ▸ hTe_eq)),
      lt_of_le_of_ne hTe_mem.2 fun h ↦ hg_T.ne (h ▸ hTe_eq)⟩
  refine ⟨Te_star, ⟨hTe_Ioo, hTe_eq⟩, fun y ⟨hy_Ioo, hy_eq⟩ ↦ ?_⟩
  have hanti : StrictAntiOn g (Set.Ioi 0) := fun u hu v hv huv ↦ by
    rw [hg_eq hu, hg_eq hv]
    exact mul_lt_mul_of_pos_left (strictAntiOn_add_div_mul_sqrt hT.le hu hv huv) (by positivity)
  by_contra hne
  exact (lt_or_gt_of_ne hne).elim
    (fun h ↦ (hanti hy_Ioo.1 hTe_Ioo.1 h).ne' (hy_eq.trans hTe_eq.symm))
    (fun h ↦ (hanti hTe_Ioo.1 hy_Ioo.1 h).ne' (hTe_eq.trans hy_eq.symm))

/-- **Explicit two-sided $\Theta(T^{2/3})$ scaling bounds for the coupled optimizer $T_e^{**}$**. -/
theorem optimal_Te_coupled_two_sided_rpow_bounds {δ : unitInterval}
    (hδ0 : 0 < (δ : ℝ)) (hδ1 : (δ : ℝ) < 1) {T Te_star εeff : ℝ}
    (hTe_mem : Te_star ∈ Set.Ioo 0 T) (hε : εeff ∈ Set.Ioo (0 : ℝ) 1)
    (hsoln : (1 / 2 : ℝ) * (T + Te_star) *
      Real.sqrt ((δ : ℝ) * (1 - (δ : ℝ)) / Te_star ^ 3) *
      gaussianPenaltyFactor εeff = (1 - (δ : ℝ)) * (1 - εeff)) :
    let A := (1 - (δ : ℝ)) * (1 - εeff)
    let B := Real.sqrt ((δ : ℝ) * (1 - (δ : ℝ))) * gaussianPenaltyFactor εeff
    (B / (2 * A)) ^ (2 / 3 : ℝ) * T ^ (2 / 3 : ℝ) < Te_star ∧
      Te_star < (B / A) ^ (2 / 3 : ℝ) * T ^ (2 / 3 : ℝ) := by
  intro A B
  have hTe_pos : 0 < Te_star := hTe_mem.1
  have hT_pos : 0 < T := hTe_pos.trans hTe_mem.2
  have hA_pos : 0 < A := mul_pos (sub_pos.mpr hδ1) (sub_pos.mpr hε.2)
  have hB_pos : 0 < B := mul_pos (Real.sqrt_pos.mpr (unitInterval_mul_one_sub_pos hδ0 hδ1))
    (gaussianPenaltyFactor_pos hε)
  have hpow_pos : 0 < Te_star ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hTe_pos _
  have hsoln' : Te_star ^ (3 / 2 : ℝ) = B / (2 * A) * (T + Te_star) := by
    rw [sqrt_var_div_cube_eq δ hTe_pos.le, ← rpow_three_halves_eq_mul_sqrt hTe_pos] at hsoln
    have h2 : (1 / 2 : ℝ) * (T + Te_star) * B / Te_star ^ (3 / 2 : ℝ) = A := by
      dsimp only [B, A]; rw [← hsoln]; ring
    rw [div_eq_iff hpow_pos.ne'] at h2
    rw [div_mul_eq_mul_div, eq_div_iff (by positivity : 2 * A ≠ 0)]; linarith
  have hlb : B / (2 * A) * T < Te_star ^ (3 / 2 : ℝ) :=
    hsoln' ▸ mul_lt_mul_of_pos_left (by linarith [hTe_mem.1]) (by positivity)
  have hub : Te_star ^ (3 / 2 : ℝ) < B / A * T := by
    rw [hsoln', show B / A * T = B / (2 * A) * (2 * T) by field_simp [hA_pos.ne']]
    exact mul_lt_mul_of_pos_left (by linarith [hTe_mem.2]) (by positivity)
  have hcancel : (Te_star ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) = Te_star := by
    rw [← Real.rpow_mul hTe_pos.le]; norm_num
  exact ⟨by have h := Real.rpow_lt_rpow (by positivity) hlb (by norm_num : (0 : ℝ) < 2 / 3)
            rwa [Real.mul_rpow (by positivity) hT_pos.le, hcancel] at h,
    by have h := Real.rpow_lt_rpow hpow_pos.le hub (by norm_num : (0 : ℝ) < 2 / 3)
       rwa [Real.mul_rpow (by positivity) hT_pos.le, hcancel] at h⟩

/-- At $\epsilon_{\mathrm{eff}} = 1 / 2$ ($b = 0$), the coupled derivative of
`leadingSuccessBitsOfErr` agrees identically with the uncoupled derivative of
`leadingSuccessBits`. -/
theorem deriv_leadingSuccessBitsOfErr_half_eq_deriv_leadingSuccessBits (δ : unitInterval) (T : ℝ)
    {Te : ℝ} (hTe : 0 < Te) :
    deriv (fun x ↦ leadingSuccessBitsOfErr δ T x (1 / 2)) Te =
      deriv (fun x ↦ leadingSuccessBits δ T x 0 (1 / 2)) Te := by
  rw [deriv_leadingSuccessBitsOfErr_Te δ T hTe, deriv_leadingSuccessBits_Te δ T hTe,
    gaussianPenaltyFactor_def, gaussianQInv_half, zero_mul, zero_add, sub_zero,
    show (δ : ℝ) * (1 - (δ : ℝ)) / (2 * Real.pi * Te ^ 3) =
      ((δ : ℝ) * (1 - (δ : ℝ)) / Te ^ 3) / (2 * Real.pi) by ring,
    Real.sqrt_div (div_nonneg (unitInterval_mul_one_sub_nonneg δ) (by positivity))]
  ring

/-- **Universal $\Omega(T^{2/3})$ regret lower bound for Estimate-then-Transmit**: for every
$\delta \in (0, 1)$, $\epsilon_{\mathrm{eff}} \in (0, 1)$, $T \ge 1$, and any $T_e \in (0, T]$,
the regret of `leadingSuccessBitsOfErr δ T Te εeff` against
$T(1 - \delta)(1 - \epsilon_{\mathrm{eff}})$ is at least $c_0 T^{2/3}$. -/
theorem strategyRegret_leadingSuccessBitsOfErr_ge_rpow_two_thirds {δ : unitInterval}
    (hδ0 : 0 < (δ : ℝ)) (hδ1 : (δ : ℝ) < 1) {εeff : ℝ} (hε : εeff ∈ Set.Ioo (0 : ℝ) 1)
    {T Te : ℝ} (hT : 1 ≤ T) (hTe : Te ∈ Set.Ioc 0 T) :
    min ((1 - (δ : ℝ)) * (1 - εeff) / 2)
        (Real.sqrt ((δ : ℝ) * (1 - (δ : ℝ))) * gaussianPenaltyFactor εeff / Real.sqrt 2) *
      T ^ (2 / 3 : ℝ) ≤
      strategyRegret (T * (1 - (δ : ℝ)) * (1 - εeff)) (leadingSuccessBitsOfErr δ T Te εeff) := by
  set A : ℝ := (1 - (δ : ℝ)) * (1 - εeff)
  set B : ℝ := Real.sqrt ((δ : ℝ) * (1 - (δ : ℝ))) * gaussianPenaltyFactor εeff
  have hT_pos : 0 < T := by linarith
  have hA_pos : 0 < A := mul_pos (sub_pos.mpr hδ1) (sub_pos.mpr hε.2)
  have hB_pos : 0 < B := mul_pos (Real.sqrt_pos.mpr (unitInterval_mul_one_sub_pos hδ0 hδ1))
    (gaussianPenaltyFactor_pos hε)
  have hT23_pos : 0 < T ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hT_pos _
  rw [strategyRegret_leadingSuccessBitsOfErr_eq]
  have h1_nn : 0 ≤ Te * A := mul_nonneg hTe.1.le hA_pos.le
  have h2_nn : 0 ≤ (T - Te) * B / Real.sqrt Te :=
    div_nonneg (mul_nonneg (sub_nonneg.mpr hTe.2) hB_pos.le) (Real.sqrt_nonneg _)
  rcases le_or_gt (T ^ (2 / 3 : ℝ) / 2) Te with hlarge | hsmall
  · calc min (A / 2) (B / Real.sqrt 2) * T ^ (2 / 3 : ℝ)
        ≤ (A / 2) * T ^ (2 / 3 : ℝ) := mul_le_mul_of_nonneg_right (min_le_left _ _) hT23_pos.le
      _ ≤ Te * A := by nlinarith
      _ ≤ Te * A + (T - Te) * B / Real.sqrt Te := le_add_of_nonneg_right h2_nn
  · have hT23_le_T : T ^ (2 / 3 : ℝ) ≤ T := by
      simpa using Real.rpow_le_rpow_of_exponent_le hT (by norm_num : (2 / 3 : ℝ) ≤ 1)
    have hsqrt_Te_le : Real.sqrt Te ≤ T ^ (1 / 3 : ℝ) / Real.sqrt 2 := by
      have h := Real.sqrt_le_sqrt hsmall.le
      rwa [Real.sqrt_div hT23_pos.le, sqrt_rpow_two_thirds hT_pos.le] at h
    have hdiv_ge : (1 / Real.sqrt 2) * T ^ (2 / 3 : ℝ) ≤ (T - Te) / Real.sqrt Te := by
      have h1 := div_le_div₀ (by linarith : 0 ≤ T - Te) (by linarith : T / 2 ≤ T - Te)
        (Real.sqrt_pos.mpr hTe.1) hsqrt_Te_le
      refine h1.trans' (le_of_eq ?_)
      have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
      rw [← div_rpow_one_third hT_pos]
      field_simp [(Real.sqrt_pos.mpr zero_lt_two).ne', (Real.rpow_pos_of_pos hT_pos _).ne']
      linarith
    have hmul := mul_le_mul_of_nonneg_left hdiv_ge hB_pos.le
    calc min (A / 2) (B / Real.sqrt 2) * T ^ (2 / 3 : ℝ)
        ≤ (B / Real.sqrt 2) * T ^ (2 / 3 : ℝ) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hT23_pos.le
      _ ≤ (T - Te) * B / Real.sqrt Te := by
          linarith [show B * ((1 / Real.sqrt 2) * T ^ (2 / 3 : ℝ)) =
            (B / Real.sqrt 2) * T ^ (2 / 3 : ℝ) by ring,
            show B * ((T - Te) / Real.sqrt Te) = (T - Te) * B / Real.sqrt Te by ring]
      _ ≤ Te * A + (T - Te) * B / Real.sqrt Te := le_add_of_nonneg_left h1_nn

/-- **Two-sided $\Theta(T^{2/3})$ regret bounds against the finite-blocklength oracle**: for any
$\delta \in (0, 1)$ and $\epsilon_{\mathrm{eff}} \in (0, 1)$, there exist constants $c_1, c_2 > 0$
and $T_0 \in \mathbb{N}$ such that for all $T \ge T_0$, every $T_e \in (0, T]$ incurs regret at
least $c_1 T^{2/3}$ against `oracleSuccessBits δ T εeff`, while a coupled stationary point
$T_e^* \in (0, T)$ achieves regret at most $c_2 T^{2/3}$. -/
theorem exists_ettRegret_oracle_two_sided_rpow_two_thirds {δ : unitInterval}
    (hδ0 : 0 < (δ : ℝ)) (hδ1 : (δ : ℝ) < 1) {εeff : ℝ}
    (hε : εeff ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∃ T₀ : ℕ, ∀ T : ℕ, T₀ ≤ T →
      (∀ Te : ℝ, Te ∈ Set.Ioc 0 (T : ℝ) →
        c₁ * (T : ℝ) ^ (2 / 3 : ℝ) ≤
          strategyRegret (oracleSuccessBits δ T εeff)
            (leadingSuccessBitsOfErr δ (T : ℝ) Te εeff)) ∧
      (∃ Te_star : ℝ, Te_star ∈ Set.Ioo 0 (T : ℝ) ∧
        deriv (fun x ↦ leadingSuccessBitsOfErr δ (T : ℝ) x εeff) Te_star = 0 ∧
        strategyRegret (oracleSuccessBits δ T εeff)
          (leadingSuccessBitsOfErr δ (T : ℝ) Te_star εeff) ≤
          c₂ * (T : ℝ) ^ (2 / 3 : ℝ)) := by
  obtain ⟨K_or, hK_or_pos, hK_or⟩ := exists_abs_oracleSuccessBits_sub_cap_le_mul_sqrt hδ0 hδ1 hε
  have hvar : 0 < (δ : ℝ) * (1 - (δ : ℝ)) := unitInterval_mul_one_sub_pos hδ0 hδ1
  set s : ℝ := Real.sqrt ((δ : ℝ) * (1 - (δ : ℝ))); set A : ℝ := (1 - (δ : ℝ)) * (1 - εeff)
  set P : ℝ := gaussianPenaltyFactor εeff; set B : ℝ := s * P
  have hA_pos : 0 < A := mul_pos (sub_pos.mpr hδ1) (sub_pos.mpr hε.2)
  have hB_pos : 0 < B := mul_pos (Real.sqrt_pos.mpr hvar) (gaussianPenaltyFactor_pos hε)
  set c₀ : ℝ := min (A / 2) (B / Real.sqrt 2)
  have hc₀_pos : 0 < c₀ := lt_min (by positivity) (by positivity)
  set α₁ : ℝ := (B / (2 * A)) ^ (2 / 3 : ℝ); set α₂ : ℝ := (B / A) ^ (2 / 3 : ℝ)
  have hα₁_pos : 0 < α₁ := Real.rpow_pos_of_pos (by positivity) _
  have hα₂_pos : 0 < α₂ := Real.rpow_pos_of_pos (by positivity) _
  obtain ⟨R₁, hR₁⟩ := Filter.eventually_atTop.mp (tendsto_sqrt_div_rpow_two_thirds_atTop.eventually
    (gt_mem_nhds (by positivity : (0 : ℝ) < c₀ / (2 * K_or))))
  refine ⟨c₀ / 2, by positivity, α₂ * A + B / Real.sqrt α₁ + K_or, by positivity,
    max (max 1 ⌈R₁⌉₊) (⌈(B / A) ^ 2⌉₊ + 1), fun T hT ↦ ?_⟩
  have hT1 : 1 ≤ T := ((le_max_left 1 _).trans (le_max_left _ _)).trans hT
  have hT_ge1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT1
  have hT_pos : (0 : ℝ) < (T : ℝ) := by linarith
  have hT23_pos : 0 < (T : ℝ) ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hT_pos _
  have hor_gap := hK_or T hT1
  have hor_sub : K_or * Real.sqrt (T : ℝ) ≤ (c₀ / 2) * (T : ℝ) ^ (2 / 3 : ℝ) := by
    have hT_R₁ : R₁ ≤ (T : ℝ) := (Nat.le_ceil R₁).trans
      (Nat.cast_le.mpr (((le_max_right 1 _).trans (le_max_left _ _)).trans hT))
    have h1 := mul_lt_mul_of_pos_left ((div_lt_iff₀ hT23_pos).mp (hR₁ (T : ℝ) hT_R₁)) hK_or_pos
    linarith [show K_or * ((c₀ / (2 * K_or)) * (T : ℝ) ^ (2 / 3 : ℝ)) =
      (c₀ / 2) * (T : ℝ) ^ (2 / 3 : ℝ) by field_simp [hK_or_pos.ne']]
  constructor
  · intro Te hTe
    have hlb := strategyRegret_leadingSuccessBitsOfErr_ge_rpow_two_thirds hδ0 hδ1 hε hT_ge1 hTe
    rw [strategyRegret_def] at hlb ⊢; dsimp only [c₀, A, B, s, P] at hlb hor_sub ⊢
    linarith [(abs_le.mp hor_gap).1]
  · have hT_large : Real.sqrt ((δ : ℝ) * (1 - (δ : ℝ)) / (T : ℝ)) * P < A := by
      have hceil : (B / A) ^ 2 < (T : ℝ) := by
        have h2 : (⌈(B / A) ^ 2⌉₊ : ℝ) + 1 ≤ (T : ℝ) := by
          exact_mod_cast ((le_max_right _ _).trans hT)
        linarith [Nat.le_ceil ((B / A) ^ 2)]
      have hBA_lt : B / A < Real.sqrt (T : ℝ) :=
        (Real.sqrt_sq (by positivity : 0 ≤ B / A)).symm ▸ Real.sqrt_lt_sqrt (sq_nonneg _) hceil
      rw [Real.sqrt_div hvar.le, div_mul_eq_mul_div, div_lt_iff₀ (Real.sqrt_pos.mpr hT_pos)]
      have hmul := (div_lt_iff₀ hA_pos).mp hBA_lt; dsimp only [B, s] at hmul; linarith
    obtain ⟨Te_star, ⟨hTe_mem, hsoln⟩, _⟩ :=
      existsUnique_optimal_Te_coupled_in_Ioo hδ0 hδ1 hT_pos hε hT_large
    obtain ⟨hTe_lb, hTe_ub⟩ := optimal_Te_coupled_two_sided_rpow_bounds hδ0 hδ1 hTe_mem hε hsoln
    refine ⟨Te_star, hTe_mem,
      (deriv_leadingSuccessBitsOfErr_Te_eq_zero_iff δ (T : ℝ) hTe_mem.1 εeff).mpr hsoln, ?_⟩
    have hreg := strategyRegret_leadingSuccessBitsOfErr_eq δ (T : ℝ) Te_star εeff
    rw [strategyRegret_def] at hreg ⊢
    have hsqrt_Te_ge : Real.sqrt α₁ * (T : ℝ) ^ (1 / 3 : ℝ) ≤ Real.sqrt Te_star := by
      rw [← sqrt_rpow_two_thirds hT_pos.le, ← Real.sqrt_mul hα₁_pos.le]
      exact Real.sqrt_le_sqrt hTe_lb.le
    have hterm1 : Te_star * A ≤ α₂ * A * (T : ℝ) ^ (2 / 3 : ℝ) := by
      have := mul_le_mul_of_nonneg_right hTe_ub.le hA_pos.le; dsimp only [α₂] at this ⊢; linarith
    have hterm2 : ((T : ℝ) - Te_star) * B / Real.sqrt Te_star ≤
        (B / Real.sqrt α₁) * (T : ℝ) ^ (2 / 3 : ℝ) := by
      have hdiv := div_le_div₀ hT_pos.le (by linarith [hTe_mem.1] : (T : ℝ) - Te_star ≤ (T : ℝ))
        (by positivity) hsqrt_Te_ge
      have hmul := mul_le_mul_of_nonneg_left hdiv hB_pos.le
      have h1 : B * ((T : ℝ) / (Real.sqrt α₁ * (T : ℝ) ^ (1 / 3 : ℝ))) =
          (B / Real.sqrt α₁) * (T : ℝ) ^ (2 / 3 : ℝ) := by
        rw [← div_rpow_one_third hT_pos]; ring
      linarith [show B * (((T : ℝ) - Te_star) / Real.sqrt Te_star) =
        ((T : ℝ) - Te_star) * B / Real.sqrt Te_star by ring]
    have hor_ub : oracleSuccessBits δ T εeff - (T : ℝ) * (1 - (δ : ℝ)) * (1 - εeff) ≤
        K_or * (T : ℝ) ^ (2 / 3 : ℝ) :=
      (abs_le.mp hor_gap).2.trans (mul_le_mul_of_nonneg_left
        (by rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le hT_ge1 (by norm_num))
        hK_or_pos.le)
    dsimp only [A, B, s, P] at hterm1 hterm2 ⊢; linarith

/-- **End-to-end discrete $O(T^{2/3})$ regret upper bound**: for any $\delta \in (0, 1)$ and
$\epsilon_{\mathrm{eff}} \in (0, 1/2]$, choosing $T_e = \lfloor T^{2/3} \rfloor$ and
$b = \mathrm{windowBackoff}\;\delta\;T_e\;\epsilon_{\mathrm{eff}}$ yields $C > 0$ and $T_0 \in
\mathbb{N}$ such that for all $T \ge T_0$, $1 \le T_e \le T$ and
`strategyRegret (oracleSuccessBits δ T εeff) (stepSuccessBits δ T Te b) ≤ C * T ^ (2 / 3)`. -/
theorem exists_stepSuccessBits_oracle_regret_le_rpow_two_thirds {δ : unitInterval}
    (hδ0 : 0 < (δ : ℝ)) (hδ1 : (δ : ℝ) < 1) {εeff : ℝ}
    (hε0 : 0 < εeff) (hε_half : εeff ≤ 1 / 2) :
    ∃ C > 0, ∃ T₀ : ℕ, ∀ T : ℕ, T₀ ≤ T →
      let Te : ℕ := ⌊(T : ℝ) ^ (2 / 3 : ℝ)⌋₊
      let b : ℝ := windowBackoff δ Te εeff
      1 ≤ Te ∧ Te ≤ T ∧
        strategyRegret (oracleSuccessBits δ T εeff) (stepSuccessBits δ T Te b) ≤
          C * (T : ℝ) ^ (2 / 3 : ℝ) := by
  have hε : εeff ∈ Set.Ioo (0 : ℝ) 1 := ⟨hε0, by linarith⟩
  obtain ⟨K_or, hK_or_pos, hK_or⟩ := exists_abs_oracleSuccessBits_sub_cap_le_mul_sqrt hδ0 hδ1 hε
  have hvar : 0 < (δ : ℝ) * (1 - (δ : ℝ)) := unitInterval_mul_one_sub_pos hδ0 hδ1
  set s : ℝ := Real.sqrt ((δ : ℝ) * (1 - (δ : ℝ))); set A : ℝ := (1 - (δ : ℝ)) * (1 - εeff)
  set P : ℝ := gaussianPenaltyFactor εeff; set B : ℝ := s * P; set q : ℝ := gaussianQInv εeff
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hvar
  have hA_pos : 0 < A := mul_pos (sub_pos.mpr hδ1) (sub_pos.mpr hε.2)
  have hB_pos : 0 < B := mul_pos hs_pos (gaussianPenaltyFactor_pos hε)
  have hq_nn : 0 ≤ q := gaussianQInv_nonneg_of_le_half hε0 hε_half
  set R : ℝ := 2 * (s * q / (1 - (δ : ℝ))) ^ 2
  refine ⟨K_or + A + Real.sqrt 2 * B + 20058 * Real.sqrt 2 / s, by positivity,
    max 8 ⌈R ^ 2⌉₊, fun T hT ↦ ?_⟩
  intro Te b
  have hT8 : 8 ≤ T := (le_max_left 8 _).trans hT
  have hT1 : 1 ≤ T := by omega
  have hT_ge1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT1
  have hT_pos : (0 : ℝ) < (T : ℝ) := by linarith
  have hT23_pos : 0 < (T : ℝ) ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hT_pos _
  have hT23_ge4 : (4 : ℝ) ≤ (T : ℝ) ^ (2 / 3 : ℝ) := by
    have h8 : (8 : ℝ) ^ (2 / 3 : ℝ) = 4 := by
      rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) by norm_num, ← Real.rpow_mul zero_le_two]; norm_num
    exact h8 ▸ Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hT8) (by norm_num)
  have hT23_le_T : (T : ℝ) ^ (2 / 3 : ℝ) ≤ (T : ℝ) := by
    simpa using Real.rpow_le_rpow_of_exponent_le hT_ge1 (by norm_num : (2 / 3 : ℝ) ≤ 1)
  have hTe_le_T23 : (Te : ℝ) ≤ (T : ℝ) ^ (2 / 3 : ℝ) := Nat.floor_le hT23_pos.le
  have hTe_ge_half : (1 / 2 : ℝ) * (T : ℝ) ^ (2 / 3 : ℝ) ≤ (Te : ℝ) := by
    linarith [Nat.lt_floor_add_one ((T : ℝ) ^ (2 / 3 : ℝ))]
  have hTe_ge1 : 1 ≤ Te := by exact_mod_cast (by linarith : (1 : ℝ) ≤ (Te : ℝ))
  have hTe_le_T : Te ≤ T := by exact_mod_cast (hTe_le_T23.trans hT23_le_T)
  have hTe_pos : (0 : ℝ) < (Te : ℝ) := Nat.cast_pos.mpr hTe_ge1
  have hsqrt_le_T23 : Real.sqrt (T : ℝ) ≤ (T : ℝ) ^ (2 / 3 : ℝ) := by
    rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le hT_ge1 (by norm_num)
  have hb0 : 0 ≤ b := by
    dsimp only [b]; rw [windowBackoff_def]; exact mul_nonneg (Real.sqrt_nonneg _) hq_nn
  have hb1 : b ≤ 1 - (δ : ℝ) := by
    have hR_le : R ≤ (T : ℝ) ^ (2 / 3 : ℝ) := by
      have hR2 : R ^ 2 ≤ (T : ℝ) :=
        (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right 8 _).trans hT))
      have h1 : R ≤ Real.sqrt (T : ℝ) := by
        rw [← Real.sqrt_sq (by positivity : 0 ≤ R)]; exact Real.sqrt_le_sqrt hR2
      exact h1.trans hsqrt_le_T23
    have hratio : s * q / (1 - (δ : ℝ)) ≤ Real.sqrt (Te : ℝ) := by
      rw [← Real.sqrt_sq (div_nonneg (mul_nonneg hs_pos.le hq_nn) (sub_nonneg.mpr hδ1.le))]
      exact Real.sqrt_le_sqrt (by dsimp only [R] at hR_le; linarith)
    dsimp only [b]; rw [windowBackoff_def, Real.sqrt_div hvar.le, div_mul_eq_mul_div,
      div_le_iff₀ (Real.sqrt_pos.mpr hTe_pos)]
    have hmul := (div_le_iff₀ (sub_pos.mpr hδ1)).mp hratio; dsimp only [s, q] at hmul ⊢; linarith
  have hback_eq_err : leadingSuccessBitsOfBackoff δ (T : ℝ) (Te : ℝ) b =
      leadingSuccessBitsOfErr δ (T : ℝ) (Te : ℝ) εeff := by
    rw [leadingSuccessBitsOfBackoff_def, leadingSuccessBitsOfErr_def, leadingSuccessBits_def,
      leadingThroughputFs_def, ← exp_neg_gaussianQInv_sq_div_two_eq hδ0 hδ1 hTe_pos.le b]
    have harg : b * Real.sqrt ((Te : ℝ) / ((δ : ℝ) * (1 - (δ : ℝ)))) = q := by
      dsimp only [b, q]; rw [windowBackoff_def, Real.sqrt_div hvar.le, Real.sqrt_div hTe_pos.le]
      field_simp [hs_pos.ne', (Real.sqrt_pos.mpr hTe_pos).ne']
    rw [harg, gaussianQ_gaussianQInv hε]; dsimp only [b]; rw [windowBackoff_def]
  have hT_div_sqrt_Te : (T : ℝ) / Real.sqrt (Te : ℝ) ≤ Real.sqrt 2 * (T : ℝ) ^ (2 / 3 : ℝ) := by
    have hsqrt_Te_ge : (T : ℝ) ^ (1 / 3 : ℝ) / Real.sqrt 2 ≤ Real.sqrt (Te : ℝ) := by
      have h := Real.sqrt_le_sqrt hTe_ge_half
      rwa [show (1 / 2 : ℝ) * (T : ℝ) ^ (2 / 3 : ℝ) = (T : ℝ) ^ (2 / 3 : ℝ) / 2 by ring,
        Real.sqrt_div hT23_pos.le, sqrt_rpow_two_thirds hT_pos.le] at h
    refine (div_le_div_of_nonneg_left hT_pos.le
      (div_pos (Real.rpow_pos_of_pos hT_pos _) (Real.sqrt_pos.mpr zero_lt_two)) hsqrt_Te_ge)
      |>.trans_eq ?_
    rw [div_div_eq_mul_div, mul_comm (T : ℝ), mul_div_assoc, div_rpow_one_third hT_pos]
  have hstep_gap : leadingSuccessBitsOfErr δ (T : ℝ) (Te : ℝ) εeff - stepSuccessBits δ T Te b ≤
      (20058 * Real.sqrt 2 / s) * (T : ℝ) ^ (2 / 3 : ℝ) := by
    have hdisc := abs_stepSuccessBits_sub_leadingSuccessBitsOfBackoff_le hδ0 hδ1
      hTe_ge1 hTe_le_T hb0 hb1
    rw [hback_eq_err, mul_assoc (Te : ℝ), Real.sqrt_mul hTe_pos.le] at hdisc
    have h1 : 20058 * ((T - Te : ℕ) : ℝ) / (Real.sqrt (Te : ℝ) * s) ≤
        (20058 / s) * ((T : ℝ) / Real.sqrt (Te : ℝ)) := by
      rw [show (20058 / s) * ((T : ℝ) / Real.sqrt (Te : ℝ)) =
        20058 * (T : ℝ) / (Real.sqrt (Te : ℝ) * s) by ring]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.sub_le T Te) (by norm_num))
        (by positivity)
    have h2 := mul_le_mul_of_nonneg_left hT_div_sqrt_Te (by positivity : 0 ≤ 20058 / s)
    linarith [(abs_le.mp hdisc).1, show (20058 / s) * (Real.sqrt 2 * (T : ℝ) ^ (2 / 3 : ℝ)) =
      (20058 * Real.sqrt 2 / s) * (T : ℝ) ^ (2 / 3 : ℝ) by ring]
  have hlead_gap : (T : ℝ) * (1 - (δ : ℝ)) * (1 - εeff) -
      leadingSuccessBitsOfErr δ (T : ℝ) (Te : ℝ) εeff ≤
      (A + Real.sqrt 2 * B) * (T : ℝ) ^ (2 / 3 : ℝ) := by
    have hreg := strategyRegret_leadingSuccessBitsOfErr_eq δ (T : ℝ) (Te : ℝ) εeff
    rw [strategyRegret_def] at hreg; rw [hreg]
    have hdiv : ((T : ℝ) - (Te : ℝ)) / Real.sqrt (Te : ℝ) ≤ (T : ℝ) / Real.sqrt (Te : ℝ) :=
      div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
    have hmul := mul_le_mul_of_nonneg_left (hdiv.trans hT_div_sqrt_Te) hB_pos.le
    have h1 : (Te : ℝ) * A ≤ A * (T : ℝ) ^ (2 / 3 : ℝ) := by nlinarith
    have h2 : ((T : ℝ) - (Te : ℝ)) * B / Real.sqrt (Te : ℝ) ≤
        Real.sqrt 2 * B * (T : ℝ) ^ (2 / 3 : ℝ) := by
      linarith [show B * (((T : ℝ) - (Te : ℝ)) / Real.sqrt (Te : ℝ)) =
        ((T : ℝ) - (Te : ℝ)) * B / Real.sqrt (Te : ℝ) by ring]
    dsimp only [A, B, s, P] at h1 h2 ⊢; linarith
  have hor_gap : oracleSuccessBits δ T εeff - (T : ℝ) * (1 - (δ : ℝ)) * (1 - εeff) ≤
      K_or * (T : ℝ) ^ (2 / 3 : ℝ) :=
    (abs_le.mp (hK_or T hT1)).2.trans (mul_le_mul_of_nonneg_left hsqrt_le_T23 hK_or_pos.le)
  exact ⟨hTe_ge1, hTe_le_T, by rw [strategyRegret_def]; linarith⟩

/-! ### 3. Optimization of the Rate Backoff $b^*$ -/

/-- `leadingSuccessBitsOfBackoff δ T Te b` coincides with
`leadingSuccessBits δ T Te b (gaussianQ (b * Real.sqrt (Te / ((δ : ℝ) * (1 - (δ : ℝ))))))`
whenever $\delta \in (0, 1)$ and $T_e \ge 0$. -/
theorem leadingSuccessBitsOfBackoff_eq_leadingSuccessBits {δ : unitInterval}
    (hδ0 : 0 < (δ : ℝ)) (hδ1 : (δ : ℝ) < 1) (T : ℝ) {Te : ℝ} (hTe : 0 ≤ Te) (b : ℝ) :
    leadingSuccessBitsOfBackoff δ T Te b =
      leadingSuccessBits δ T Te b
        (gaussianQ (b * Real.sqrt (Te / ((δ : ℝ) * (1 - (δ : ℝ)))))) := by
  rw [leadingSuccessBitsOfBackoff_def, leadingSuccessBits_def, leadingThroughputFs_def,
    exp_neg_gaussianQInv_sq_div_two_eq hδ0 hδ1 hTe b]

/-- Exact derivative of the leading-order throughput `b ↦ leadingSuccessBitsOfBackoff δ T Te b`
with respect to the rate backoff $b$ (with cancellation of the $-b$ and $+b$ Gaussian density
terms):
$$\frac{\partial \mathcal{N}}{\partial b} = (T - T_e)\left(-(1 - \epsilon_{\mathrm{eff}}(b)) +
(1 - \delta) e^{-\frac{b^2 T_e}{2\delta(1 - \delta)}}
\sqrt{\frac{T_e}{2\pi \delta(1 - \delta)}}\right).$$ -/
theorem hasDerivAt_leadingSuccessBitsOfBackoff {δ : unitInterval}
    (hδ0 : 0 < (δ : ℝ)) (hδ1 : (δ : ℝ) < 1) (T : ℝ) {Te : ℝ} (hTe : 0 < Te) (b : ℝ) :
    HasDerivAt (leadingSuccessBitsOfBackoff δ T Te)
      ((T - Te) *
        (-(1 - gaussianQ (b * Real.sqrt (Te / ((δ : ℝ) * (1 - (δ : ℝ)))))) +
          (1 - (δ : ℝ)) *
            Real.exp (-(b ^ 2 * Te) / (2 * ((δ : ℝ) * (1 - (δ : ℝ))))) *
            Real.sqrt (Te / (2 * Real.pi * (δ : ℝ) * (1 - (δ : ℝ)))))) b := by
  have hvar : 0 < (δ : ℝ) * (1 - (δ : ℝ)) := unitInterval_mul_one_sub_pos hδ0 hδ1
  set s : ℝ := Real.sqrt (Te / ((δ : ℝ) * (1 - (δ : ℝ))))
  have hs_sq : s ^ 2 = Te / ((δ : ℝ) * (1 - (δ : ℝ))) :=
    Real.sq_sqrt (div_nonneg hTe.le hvar.le)
  have hd_lin : HasDerivAt (fun x : ℝ ↦ 1 - (δ : ℝ) - x) (-1) b := by
    simpa using (hasDerivAt_const b (1 - (δ : ℝ))).fun_sub (hasDerivAt_id b)
  have hd_q : HasDerivAt (fun x : ℝ ↦ 1 - gaussianQ (x * s))
      (gaussianPDFReal 0 1 (b * s) * s) b := by
    have h1 : HasDerivAt (fun x : ℝ ↦ x * s) s b := by
      simpa using (hasDerivAt_id b).mul_const s
    simpa using (hasDerivAt_const b (1 : ℝ)).fun_sub ((hasDerivAt_gaussianQ (b * s)).comp b h1)
  have hd_exp : HasDerivAt
      (fun x : ℝ ↦ Real.exp (-(x ^ 2 * Te) / (2 * ((δ : ℝ) * (1 - (δ : ℝ))))))
      (Real.exp (-(b ^ 2 * Te) / (2 * ((δ : ℝ) * (1 - (δ : ℝ))))) *
        (-(b * Te) / ((δ : ℝ) * (1 - (δ : ℝ))))) b := by
    have hp : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * b) b := by simpa using hasDerivAt_pow 2 b
    refine (((hp.mul_const Te).fun_neg).div_const
      (2 * ((δ : ℝ) * (1 - (δ : ℝ))))).exp.congr_deriv ?_
    field_simp [hvar.ne']
  rw [show leadingSuccessBitsOfBackoff δ T Te =
      fun x ↦ (T - Te) *
        ((1 - (δ : ℝ) - x) * (1 - gaussianQ (x * s)) -
          Real.sqrt ((δ : ℝ) * (1 - (δ : ℝ)) / (2 * Real.pi * Te)) *
            Real.exp (-(x ^ 2 * Te) / (2 * ((δ : ℝ) * (1 - (δ : ℝ)))))) from
    funext fun x ↦ leadingSuccessBitsOfBackoff_def δ T Te x]
  refine (((hd_lin.fun_mul hd_q).fun_sub
    (hd_exp.const_mul (Real.sqrt ((δ : ℝ) * (1 - (δ : ℝ)) / (2 * Real.pi * Te))))).const_mul
    (T - Te)).congr_deriv ?_
  have hpdf : gaussianPDFReal 0 1 (b * s) =
      (Real.sqrt (2 * Real.pi))⁻¹ *
        Real.exp (-(b ^ 2 * Te) / (2 * ((δ : ℝ) * (1 - (δ : ℝ))))) := by
    rw [TauCeti.Probability.gaussianPDFReal_zero_one]
    congr 2; rw [mul_pow, hs_sq]; field_simp [hvar.ne']
  have hrad1 : (Real.sqrt (2 * Real.pi))⁻¹ * s =
      Real.sqrt (Te / (2 * Real.pi * (δ : ℝ) * (1 - (δ : ℝ)))) := by
    dsimp only [s]
    rw [← one_div, ← Real.sqrt_one, ← Real.sqrt_div zero_le_one,
      ← Real.sqrt_mul (by positivity)]
    congr 1; field_simp [Real.pi_pos.ne', hvar.ne']
  have hrad2 :
      Real.sqrt ((δ : ℝ) * (1 - (δ : ℝ)) / (2 * Real.pi * Te)) *
        (Te / ((δ : ℝ) * (1 - (δ : ℝ)))) =
        Real.sqrt (Te / (2 * Real.pi * (δ : ℝ) * (1 - (δ : ℝ)))) := by
    rw [← Real.sqrt_sq (div_nonneg hTe.le hvar.le), ← Real.sqrt_mul (by positivity)]
    congr 1; field_simp [Real.pi_pos.ne', hTe.ne', hvar.ne']
  rw [hpdf,
    show (Real.sqrt (2 * Real.pi))⁻¹ *
        Real.exp (-(b ^ 2 * Te) / (2 * ((δ : ℝ) * (1 - (δ : ℝ))))) * s =
      Real.exp (-(b ^ 2 * Te) / (2 * ((δ : ℝ) * (1 - (δ : ℝ))))) *
        Real.sqrt (Te / (2 * Real.pi * (δ : ℝ) * (1 - (δ : ℝ)))) by rw [← hrad1]; ring,
    show Real.sqrt ((δ : ℝ) * (1 - (δ : ℝ)) / (2 * Real.pi * Te)) *
        (Real.exp (-(b ^ 2 * Te) / (2 * ((δ : ℝ) * (1 - (δ : ℝ))))) *
          (-(b * Te) / ((δ : ℝ) * (1 - (δ : ℝ))))) =
      -b * Real.exp (-(b ^ 2 * Te) / (2 * ((δ : ℝ) * (1 - (δ : ℝ))))) *
        Real.sqrt (Te / (2 * Real.pi * (δ : ℝ) * (1 - (δ : ℝ)))) by rw [← hrad2]; ring]
  ring

/-- Pointwise `deriv` formula for `b ↦ leadingSuccessBitsOfBackoff δ T Te b`. -/
theorem deriv_leadingSuccessBitsOfBackoff {δ : unitInterval}
    (hδ0 : 0 < (δ : ℝ)) (hδ1 : (δ : ℝ) < 1) (T : ℝ) {Te : ℝ} (hTe : 0 < Te) (b : ℝ) :
    deriv (leadingSuccessBitsOfBackoff δ T Te) b =
      (T - Te) *
        (-(1 - gaussianQ (b * Real.sqrt (Te / ((δ : ℝ) * (1 - (δ : ℝ)))))) +
          (1 - (δ : ℝ)) *
            Real.exp (-(b ^ 2 * Te) / (2 * ((δ : ℝ) * (1 - (δ : ℝ))))) *
            Real.sqrt (Te / (2 * Real.pi * (δ : ℝ) * (1 - (δ : ℝ))))) :=
  (hasDerivAt_leadingSuccessBitsOfBackoff hδ0 hδ1 T hTe b).deriv

/-- First-order optimality condition for the rate backoff $b^*$ (with $0 < T_e < T$ and
$\delta \in (0, 1)$): the derivative of `leadingSuccessBitsOfBackoff δ T Te` vanishes at $b^*$
if and only if $\epsilon_{\mathrm{eff}}^* = Q\left(b^* \sqrt{\frac{T_e}{\delta(1 - \delta)}}\right)$
satisfies
$$(1 - \delta) e^{-(Q^{-1}(\epsilon_{\mathrm{eff}}^*))^2 / 2}
\sqrt{\frac{T_e}{2\pi \delta(1 - \delta)}} = 1 - \epsilon_{\mathrm{eff}}^*.$$ -/
theorem deriv_leadingSuccessBitsOfBackoff_eq_zero_iff {δ : unitInterval}
    (hδ0 : 0 < (δ : ℝ)) (hδ1 : (δ : ℝ) < 1) {T Te : ℝ} (hTe : 0 < Te) (hTeT : Te < T)
    (b_star : ℝ) :
    let εeff_star := gaussianQ (b_star * Real.sqrt (Te / ((δ : ℝ) * (1 - (δ : ℝ)))))
    deriv (leadingSuccessBitsOfBackoff δ T Te) b_star = 0 ↔
      (1 - (δ : ℝ)) * Real.exp (-(gaussianQInv εeff_star) ^ 2 / 2) *
        Real.sqrt (Te / (2 * Real.pi * (δ : ℝ) * (1 - (δ : ℝ)))) = 1 - εeff_star := by
  intro εeff_star
  have hTt : T - Te ≠ 0 := (sub_pos.mpr hTeT).ne'
  rw [deriv_leadingSuccessBitsOfBackoff hδ0 hδ1 T hTe b_star, mul_eq_zero,
    or_iff_right hTt, ← exp_neg_gaussianQInv_sq_div_two_eq hδ0 hδ1 hTe.le b_star]
  change -(1 - εeff_star) +
    (1 - (δ : ℝ)) * Real.exp (-(gaussianQInv εeff_star) ^ 2 / 2) *
      Real.sqrt (Te / (2 * Real.pi * (δ : ℝ) * (1 - (δ : ℝ)))) = 0 ↔ _
  constructor <;> intro h <;> linarith

/-- The derivative `b ↦ deriv (leadingSuccessBitsOfBackoff δ T Te) b` is strictly decreasing on
$[0, \infty)$ whenever $\delta \in (0, 1)$ and $0 < T_e < T$. -/
theorem strictAntiOn_deriv_leadingSuccessBitsOfBackoff {δ : unitInterval}
    (hδ0 : 0 < (δ : ℝ)) (hδ1 : (δ : ℝ) < 1) {T Te : ℝ} (hTe : 0 < Te) (hTeT : Te < T) :
    StrictAntiOn (deriv (leadingSuccessBitsOfBackoff δ T Te)) (Set.Ici 0) := by
  intro b₁ hb₁ b₂ hb₂ hlt
  rw [Set.mem_Ici] at hb₁ hb₂
  rw [deriv_leadingSuccessBitsOfBackoff hδ0 hδ1 T hTe b₁,
    deriv_leadingSuccessBitsOfBackoff hδ0 hδ1 T hTe b₂]
  have hvar : 0 < (δ : ℝ) * (1 - (δ : ℝ)) := unitInterval_mul_one_sub_pos hδ0 hδ1
  have hs_pos : 0 < Real.sqrt (Te / ((δ : ℝ) * (1 - (δ : ℝ)))) :=
    Real.sqrt_pos.mpr (div_pos hTe hvar)
  have hq_lt := strictAnti_gaussianQ (mul_lt_mul_of_pos_right hlt hs_pos)
  have hsq_lt : b₁ ^ 2 < b₂ ^ 2 := sq_lt_sq.mpr (by
    rw [abs_of_nonneg hb₁, abs_of_nonneg hb₂]; exact hlt)
  have hexp_lt :
      Real.exp (-(b₂ ^ 2 * Te) / (2 * ((δ : ℝ) * (1 - (δ : ℝ))))) <
        Real.exp (-(b₁ ^ 2 * Te) / (2 * ((δ : ℝ) * (1 - (δ : ℝ))))) :=
    Real.exp_lt_exp.mpr ((div_lt_div_iff_of_pos_right (by positivity)).mpr
      (by linarith [mul_lt_mul_of_pos_right hsq_lt hTe]))
  have hcoef_pos :
      0 < (1 - (δ : ℝ)) * Real.sqrt (Te / (2 * Real.pi * (δ : ℝ) * (1 - (δ : ℝ)))) :=
    mul_pos (sub_pos.mpr hδ1) (Real.sqrt_pos.mpr (by positivity))
  exact mul_lt_mul_of_pos_left (by nlinarith) (sub_pos.mpr hTeT)

/-- **Strict global maximality of $b^*$ on $[0, \infty)$**: if $\delta \in (0, 1)$, $0 < T_e < T$,
and $b^* \ge 0$ satisfies the first-order optimality equation, then for every $b \ge 0$ with
$b \ne b^*$,
$$\mathcal{N}(b, \delta, T, T_e) < \mathcal{N}(b^*, \delta, T, T_e).$$ -/
theorem leadingSuccessBitsOfBackoff_lt_of_eq_soln {δ : unitInterval}
    (hδ0 : 0 < (δ : ℝ)) (hδ1 : (δ : ℝ) < 1) {T Te : ℝ} (hTe : 0 < Te) (hTeT : Te < T)
    {b_star b : ℝ} (hb_star : 0 ≤ b_star) (hb : 0 ≤ b) (hne : b ≠ b_star)
    (hsoln :
      let εeff_star := gaussianQ (b_star * Real.sqrt (Te / ((δ : ℝ) * (1 - (δ : ℝ)))))
      (1 - (δ : ℝ)) * Real.exp (-(gaussianQInv εeff_star) ^ 2 / 2) *
        Real.sqrt (Te / (2 * Real.pi * (δ : ℝ) * (1 - (δ : ℝ)))) = 1 - εeff_star) :
    leadingSuccessBitsOfBackoff δ T Te b < leadingSuccessBitsOfBackoff δ T Te b_star := by
  let f : ℝ → ℝ := leadingSuccessBitsOfBackoff δ T Te
  have hf_zero : deriv f b_star = 0 :=
    (deriv_leadingSuccessBitsOfBackoff_eq_zero_iff hδ0 hδ1 hTe hTeT b_star).mpr hsoln
  have hanti := strictAntiOn_deriv_leadingSuccessBitsOfBackoff hδ0 hδ1 hTe hTeT
  have hcont_all : Continuous f :=
    Differentiable.continuous fun x ↦
      (hasDerivAt_leadingSuccessBitsOfBackoff hδ0 hδ1 T hTe x).differentiableAt
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hmono : StrictMonoOn f (Set.Icc b b_star) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc b b_star) hcont_all.continuousOn fun x hx ↦ ?_
      rw [interior_Icc] at hx; rw [← hf_zero]; exact hanti (hb.trans hx.1.le) hb_star hx.2
    exact hmono ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hlt
  · have hdec : StrictAntiOn f (Set.Icc b_star b) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc b_star b) hcont_all.continuousOn fun x hx ↦ ?_
      rw [interior_Icc] at hx; rw [← hf_zero]; exact hanti hb_star (hb_star.trans hx.1.le) hx.1
    exact hdec ⟨le_rfl, hgt.le⟩ ⟨hgt.le, le_rfl⟩ hgt

/-- **Global maximality of $b^*$ on $[0, \infty)$**: for every $b \ge 0$,
$\mathcal{N}(b, \delta, T, T_e) \le \mathcal{N}(b^*, \delta, T, T_e)$. -/
theorem leadingSuccessBitsOfBackoff_le_of_eq_soln {δ : unitInterval}
    (hδ0 : 0 < (δ : ℝ)) (hδ1 : (δ : ℝ) < 1) {T Te : ℝ} (hTe : 0 < Te) (hTeT : Te < T)
    {b_star b : ℝ} (hb_star : 0 ≤ b_star) (hb : 0 ≤ b)
    (hsoln :
      let εeff_star := gaussianQ (b_star * Real.sqrt (Te / ((δ : ℝ) * (1 - (δ : ℝ)))))
      (1 - (δ : ℝ)) * Real.exp (-(gaussianQInv εeff_star) ^ 2 / 2) *
        Real.sqrt (Te / (2 * Real.pi * (δ : ℝ) * (1 - (δ : ℝ)))) = 1 - εeff_star) :
    leadingSuccessBitsOfBackoff δ T Te b ≤ leadingSuccessBitsOfBackoff δ T Te b_star := by
  rcases eq_or_ne b b_star with rfl | hne
  · exact le_rfl
  · exact (leadingSuccessBitsOfBackoff_lt_of_eq_soln hδ0 hδ1 hTe hTeT hb_star hb hne hsoln).le

/-- **Existence and uniqueness of the optimal rate backoff $b^* > 0$**: whenever
$\delta \in (0, 1)$, $T_e > 0$, and
$\frac{1}{2} < (1 - \delta)\sqrt{\frac{T_e}{2\pi \delta(1 - \delta)}}$, there exists a unique
$b^* \in (0, \infty)$ (with corresponding effective block error probability
$\epsilon_{\mathrm{eff}}^* = Q\left(b^* \sqrt{\frac{T_e}{\delta(1 - \delta)}}\right) \in (0, 1/2)$)
satisfying the first-order backoff optimality equation. -/
theorem existsUnique_optimal_backoff_pos {δ : unitInterval}
    (hδ0 : 0 < (δ : ℝ)) (hδ1 : (δ : ℝ) < 1) {Te : ℝ} (hTe : 0 < Te)
    (hTe_large :
      (1 / 2 : ℝ) < (1 - (δ : ℝ)) * Real.sqrt (Te / (2 * Real.pi * (δ : ℝ) * (1 - (δ : ℝ))))) :
    ∃! b_star : ℝ, 0 < b_star ∧
      let εeff_star := gaussianQ (b_star * Real.sqrt (Te / ((δ : ℝ) * (1 - (δ : ℝ)))))
      εeff_star ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧
        (1 - (δ : ℝ)) * Real.exp (-(gaussianQInv εeff_star) ^ 2 / 2) *
          Real.sqrt (Te / (2 * Real.pi * (δ : ℝ) * (1 - (δ : ℝ)))) = 1 - εeff_star := by
  have hvar : 0 < (δ : ℝ) * (1 - (δ : ℝ)) := unitInterval_mul_one_sub_pos hδ0 hδ1
  set s : ℝ := Real.sqrt (Te / ((δ : ℝ) * (1 - (δ : ℝ))))
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (div_pos hTe hvar)
  have hs_sq : s ^ 2 = Te / ((δ : ℝ) * (1 - (δ : ℝ))) :=
    Real.sq_sqrt (div_nonneg hTe.le hvar.le)
  set C : ℝ := (1 - (δ : ℝ)) * Real.sqrt (Te / (2 * Real.pi * (δ : ℝ) * (1 - (δ : ℝ))))
  have hC_gt : (1 / 2 : ℝ) < C := hTe_large
  have h2C_gt : 1 < 2 * C := by linarith
  let h : ℝ → ℝ := fun b ↦
    C * Real.exp (-(b ^ 2 * Te) / (2 * ((δ : ℝ) * (1 - (δ : ℝ))))) - (1 - gaussianQ (b * s))
  have hh0 : 0 < h 0 := by
    dsimp only [h]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, neg_zero,
      zero_div, Real.exp_zero, mul_one, gaussianQ_zero]
    linarith
  set b₁ : ℝ := Real.sqrt (2 * Real.log (2 * C)) / s
  have hlog_pos : 0 < Real.log (2 * C) := Real.log_pos h2C_gt
  have hb₁_pos : 0 < b₁ := div_pos (Real.sqrt_pos.mpr (by positivity)) hs_pos
  have hhb₁ : h b₁ < 0 := by
    dsimp only [h]
    have hexp_eq :
        -(b₁ ^ 2 * Te) / (2 * ((δ : ℝ) * (1 - (δ : ℝ)))) = -Real.log (2 * C) := by
      have h1 : b₁ ^ 2 * s ^ 2 = 2 * Real.log (2 * C) := by
        dsimp only [b₁]
        rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hs_pos.ne'), Real.sq_sqrt (by positivity)]
      have h2 : -(b₁ ^ 2 * Te) / (2 * ((δ : ℝ) * (1 - (δ : ℝ)))) = -(b₁ ^ 2 * s ^ 2) / 2 := by
        rw [hs_sq]; field_simp [hvar.ne']
      rw [h2, h1]; ring
    rw [hexp_eq, Real.exp_neg, Real.exp_log (by positivity)]
    have hq_lt : gaussianQ (b₁ * s) < 1 / 2 := by
      rw [← gaussianQ_zero]; exact strictAnti_gaussianQ (mul_pos hb₁_pos hs_pos)
    have hC_inv : C * (2 * C)⁻¹ = 1 / 2 := by field_simp [(by positivity : C ≠ 0)]
    linarith
  have hh_eq_deriv : ∀ b : ℝ,
      deriv (leadingSuccessBitsOfBackoff δ (Te + 1) Te) b = h b := fun b ↦ by
    rw [deriv_leadingSuccessBitsOfBackoff hδ0 hδ1 (Te + 1) hTe b]; dsimp only [h, C, s]; ring
  have hh_cont : Continuous h :=
    (by fun_prop : Continuous fun b : ℝ ↦
      C * Real.exp (-(b ^ 2 * Te) / (2 * ((δ : ℝ) * (1 - (δ : ℝ)))))).sub
      (continuous_const.sub (continuous_gaussianQ.comp (by fun_prop)))
  have hh_anti : StrictAntiOn h (Set.Ici 0) := fun u hu v hv huv ↦ by
    rw [← hh_eq_deriv u, ← hh_eq_deriv v]
    exact strictAntiOn_deriv_leadingSuccessBitsOfBackoff hδ0 hδ1 hTe (lt_add_one Te) hu hv huv
  obtain ⟨b_star, hb_mem, hb_eq⟩ :=
    intermediate_value_Icc' hb₁_pos.le hh_cont.continuousOn ⟨hhb₁.le, hh0.le⟩
  have hb_star_pos : 0 < b_star :=
    lt_of_le_of_ne hb_mem.1 fun h0 ↦ hh0.ne' (h0 ▸ hb_eq)
  have hε_Ioo : gaussianQ (b_star * s) ∈ Set.Ioo (0 : ℝ) (1 / 2) := by
    refine ⟨gaussianQ_pos _, ?_⟩
    rw [← gaussianQ_zero]; exact strictAnti_gaussianQ (mul_pos hb_star_pos hs_pos)
  have hsoln_iff : ∀ b : ℝ,
      (1 - (δ : ℝ)) * Real.exp (-(gaussianQInv (gaussianQ (b * s))) ^ 2 / 2) *
        Real.sqrt (Te / (2 * Real.pi * (δ : ℝ) * (1 - (δ : ℝ)))) =
        1 - gaussianQ (b * s) ↔ h b = 0 := fun b ↦ by
    dsimp only [h, C, s]
    rw [exp_neg_gaussianQInv_sq_div_two_eq hδ0 hδ1 hTe.le b]
    constructor <;> intro h0 <;> linarith
  refine ⟨b_star, ⟨hb_star_pos, hε_Ioo, (hsoln_iff b_star).mpr hb_eq⟩, ?_⟩
  rintro y ⟨hy_pos, _, hy_soln⟩
  have hy_eq : h y = 0 := (hsoln_iff y).mp hy_soln
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (hh_anti hy_pos.le hb_star_pos.le hlt).ne' (hy_eq.trans hb_eq.symm)
  · exact (hh_anti hb_star_pos.le hy_pos.le hgt).ne' (hb_eq.trans hy_eq.symm)

end Papers.arxiv_2507_08599

end
