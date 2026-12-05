module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ralph Howard, "The Gronwall inequality",
   arXiv:2503.23639 (v1), https://arxiv.org/abs/2503.23639. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.NonautonomousFlow
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The Gronwall Inequality for Perturbed Nonautonomous Differential Equations

This module formalizes Ralph Howard, *"The Gronwall Inequality"*, `arXiv:2503.23639v1`, under
standard Lean axioms. Given two vector-valued curves $y, z : [a, b] \to U \subseteq X$ in a real
normed space $X$ solving $y'(t) = f(t, y(t))$ with $y(a) = y_0$ and $z'(t) = g(t, z(t))$ with
$z(a) = z_0$, where $g(t, \cdot)$ is $C$-Lipschitz on $U$ and $\|f(t, y(t)) - g(t, y(t))\| \le
\phi(t)$ for a continuous function $\phi : [a, b] \to \mathbb{R}$, we establish the two-ODE
Gronwall estimate
$$\|y(t) - z(t)\| \le e^{C|t - a|}\|y_0 - z_0\| +
  e^{C|t - a|} \int_a^t e^{-C|s - a|} \phi(s)\,\mathrm{d}s$$
for all $t \in [a, b]$, together with all regularity lemmas, remarks, corollaries, sharpness
identities, and infinite-dimensional Banach-space Peano witnesses surrounding Howard's note.

## Main declarations

- `Papers.arxiv_2503_23639.exists_lipschitzOnWith_norm_of_hasDerivWithinAt`,
  `Papers.arxiv_2503_23639.absolutelyContinuousOnInterval_norm_of_hasDerivWithinAt`,
  `Papers.arxiv_2503_23639.ae_differentiableAt_norm_of_hasDerivWithinAt`,
  `Papers.arxiv_2503_23639.integral_deriv_norm_eq_sub`,
  `Papers.arxiv_2503_23639.abs_deriv_norm_le_of_hasDerivAt`,
  `Papers.arxiv_2503_23639.deriv_norm_le_of_hasDerivAt`: curve-norm Lipschitz continuity,
  absolute continuity, almost-everywhere differentiability, Fundamental Theorem of Calculus, and
  pointwise norm-derivative bound $\frac{\mathrm{d}}{\mathrm{d}t}\|x(t)\| \le \|x'(t)\|$.
- `Papers.arxiv_2503_23639.exp_neg_mul_sub_le_integral_iff`,
  `Papers.arxiv_2503_23639.exp_neg_mul_norm_sub_le_integral_of_continuousOn_deriv`,
  `Papers.arxiv_2503_23639.exp_neg_mul_norm_sub_le_integral_of_hasDerivWithinAt_right`,
  `Papers.arxiv_2503_23639.norm_le_exp_mul_add_integral_of_hasDerivWithinAt_right`:
  integrating-factor equivalence and both the $C^1$ absolute-continuity/FTC integrating-factor
  inequality and the right-derivative Dini-slope integrating-factor inequality.
- `Papers.arxiv_2503_23639.gronwall_inequality`,
  `Papers.arxiv_2503_23639.gronwall_inequality_of_hasDerivAt_Ioo`: two-ODE Gronwall inequality
  on $[a, b]$ under within-interval derivatives and under interior derivatives.
- `Papers.arxiv_2503_23639.gronwall_inequality_of_uniform_bound`: Gronwall inequality under a
  uniform spatial discrepancy bound $\|f(t, x) - g(t, x)\| \le \phi(t)$ on $U$.
- `Papers.arxiv_2503_23639.gronwall_inequality_same_init`,
  `Papers.arxiv_2503_23639.gronwall_inequality_nearby_lipschitz`,
  `Papers.arxiv_2503_23639.gronwall_inequality_nearby_lipschitz_via_aux`,
  `Papers.arxiv_2503_23639.existsUnique_aux_and_norm_sub_le_of_global_lipschitz`: estimates for
  possibly non-Lipschitz differential equations via comparison with a nearby Lipschitz field and
  its canonical Banach-space flow `ODE.nonautFlow`.
- `Papers.arxiv_2503_23639.gronwall_inequality_same_ode`,
  `Papers.arxiv_2503_23639.eqOn_of_ivp_lipschitz`: standard homogeneous Gronwall inequality for
  two solutions of a single Lipschitz ODE and uniqueness of initial value problems.
- `Papers.arxiv_2503_23639.gronwall_inequality_sharp_equality`,
  `Papers.arxiv_2503_23639.exists_infiniteDimensional_banach_gronwall_witness`: exact equality
  attainment along unit rays and a concrete infinite-dimensional Banach-space witness on
  $\ell^\infty(\mathbb{N}) = (\mathbb{N} \to_b \mathbb{R})$ exhibiting non-Lipschitz Peano
  non-uniqueness alongside all hypotheses of the paper.

## Source correspondence

- Theorem 2.1 (Eqs. (2.3)–(2.5), `main.tex:127–149`): `gronwall_inequality`,
  `gronwall_inequality_of_hasDerivAt_Ioo`.
- Remark 2.2 (Eq. (2.6), `main.tex:151–161`): `gronwall_inequality_of_uniform_bound`.
- Remark 2.3 (`main.tex:163–186`): `gronwall_inequality_same_init`,
  `gronwall_inequality_nearby_lipschitz`, `gronwall_inequality_nearby_lipschitz_via_aux`,
  `existsUnique_aux_and_norm_sub_le_of_global_lipschitz`.
- Proof of Theorem 2.1 (`main.tex:188–215`):
  `exists_lipschitzOnWith_norm_of_hasDerivWithinAt`,
  `absolutelyContinuousOnInterval_norm_of_hasDerivWithinAt`,
  `ae_differentiableAt_norm_of_hasDerivWithinAt`, `integral_deriv_norm_eq_sub`,
  `abs_deriv_norm_le_of_hasDerivAt`, `deriv_norm_le_of_hasDerivAt`,
  `exp_neg_mul_sub_le_integral_iff`,
  `exp_neg_mul_norm_sub_le_integral_of_continuousOn_deriv`,
  `exp_neg_mul_norm_sub_le_integral_of_hasDerivWithinAt_right`,
  `norm_le_exp_mul_add_integral_of_hasDerivWithinAt_right`.
- Corollary 2.4 (Eqs. (2.9)–(2.10), `main.tex:219–242`):
  `gronwall_inequality_same_ode`, `eqOn_of_ivp_lipschitz`.
-/

public section

open Filter Function intervalIntegral MeasureTheory Metric Real Set Topology
open scoped BoundedContinuousFunction NNReal

namespace Papers.arxiv_2503_23639

/-! ### 1. Curve-Norm Regularity and Integrating-Factor Inequalities -/

/-- If a curve `x : ℝ → X` in a real normed space has continuous within-interval derivative `x'` on
`[a, b]`, then its scalar norm profile `t ↦ ‖x t‖` is Lipschitz on `[a, b]`. -/
theorem exists_lipschitzOnWith_norm_of_hasDerivWithinAt
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {a b : ℝ} {x x' : ℝ → X}
    (hx' : ∀ t ∈ Icc a b, HasDerivWithinAt x (x' t) (Icc a b) t)
    (hx'_cont : ContinuousOn x' (Icc a b)) :
    ∃ L : ℝ≥0, LipschitzOnWith L (fun t ↦ ‖x t‖) (Icc a b) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hx'_cont
  refine ⟨⟨max M 0, le_max_right M 0⟩, LipschitzOnWith.of_dist_le_mul fun s hs t ht ↦ ?_⟩
  rw [Real.dist_eq, Real.dist_eq]; change |‖x s‖ - ‖x t‖| ≤ max M 0 * |s - t|
  have hsub : ‖x s - x t‖ ≤ max M 0 * ‖s - t‖ :=
    (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le hx'
      (fun r hr ↦ (hM r hr).trans (le_max_left M 0)) ht hs
  exact (abs_norm_sub_norm_le (x s) (x t)).trans (by simpa only [Real.norm_eq_abs] using hsub)

/-- If `a ≤ b` and `x : ℝ → X` has continuous within-interval derivative `x'` on `[a, b]`, then
`t ↦ ‖x t‖` is absolutely continuous on the interval `[a, b]`. -/
theorem absolutelyContinuousOnInterval_norm_of_hasDerivWithinAt
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {a b : ℝ} {x x' : ℝ → X} (hab : a ≤ b)
    (hx' : ∀ t ∈ Icc a b, HasDerivWithinAt x (x' t) (Icc a b) t)
    (hx'_cont : ContinuousOn x' (Icc a b)) :
    AbsolutelyContinuousOnInterval (fun t ↦ ‖x t‖) a b := by
  obtain ⟨L, hL⟩ := exists_lipschitzOnWith_norm_of_hasDerivWithinAt hx' hx'_cont
  rw [← uIcc_of_le hab] at hL; exact hL.absolutelyContinuousOnInterval

/-- If `a ≤ b` and `x : ℝ → X` has continuous within-interval derivative `x'` on `[a, b]`, then
`t ↦ ‖x t‖` is differentiable at almost every `t ∈ [a, b]`. -/
theorem ae_differentiableAt_norm_of_hasDerivWithinAt
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {a b : ℝ} {x x' : ℝ → X} (hab : a ≤ b)
    (hx' : ∀ t ∈ Icc a b, HasDerivWithinAt x (x' t) (Icc a b) t)
    (hx'_cont : ContinuousOn x' (Icc a b)) :
    ∀ᵐ t : ℝ, t ∈ Icc a b → DifferentiableAt ℝ (fun s ↦ ‖x s‖) t := by
  have hac := (absolutelyContinuousOnInterval_norm_of_hasDerivWithinAt hab hx'
    hx'_cont).ae_differentiableAt
  rwa [uIcc_of_le hab] at hac

/-- Fundamental Theorem of Calculus for the norm of a continuously differentiable curve: if
`x : ℝ → X` has continuous within-interval derivative `x'` on `[a, b]`, then for every
`t ∈ [a, b]`, `(∫ s in a..t, deriv (fun r ↦ ‖x r‖) s) = ‖x t‖ - ‖x a‖`. -/
theorem integral_deriv_norm_eq_sub
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {a b t : ℝ} {x x' : ℝ → X}
    (hx' : ∀ s ∈ Icc a b, HasDerivWithinAt x (x' s) (Icc a b) s)
    (hx'_cont : ContinuousOn x' (Icc a b)) (ht : t ∈ Icc a b) :
    (∫ s in a..t, deriv (fun r ↦ ‖x r‖) s) = ‖x t‖ - ‖x a‖ :=
  ((absolutelyContinuousOnInterval_norm_of_hasDerivWithinAt (ht.1.trans ht.2) hx' hx'_cont).mono
    (by rw [uIcc_of_le ht.1, uIcc_of_le (ht.1.trans ht.2)]; exact Icc_subset_Icc_right ht.2)
    ).integral_deriv_eq_sub

/-- Two-sided bound on the derivative of the norm of a differentiable curve: if `x : ℝ → X` has
derivative `v` at `t` and `s ↦ ‖x s‖` is differentiable at `t`, then
`|deriv (fun s ↦ ‖x s‖) t| ≤ ‖v‖`. -/
theorem abs_deriv_norm_le_of_hasDerivAt
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {x : ℝ → X} {v : X} {t : ℝ}
    (hx : HasDerivAt x v t) (hdiff : DifferentiableAt ℝ (fun s ↦ ‖x s‖) t) :
    |deriv (fun s ↦ ‖x s‖) t| ≤ ‖v‖ := by
  have h1 : Tendsto (fun s ↦ ‖slope (fun r ↦ ‖x r‖) t s‖) (𝓝[≠] t)
      (𝓝 ‖deriv (fun s ↦ ‖x s‖) t‖) :=
    (continuous_norm.tendsto _).comp (hasDerivAt_iff_tendsto_slope.mp hdiff.hasDerivAt)
  have h2 : Tendsto (fun s ↦ ‖slope x t s‖) (𝓝[≠] t) (𝓝 ‖v‖) :=
    (continuous_norm.tendsto _).comp (hasDerivAt_iff_tendsto_slope.mp hx)
  simpa only [Real.norm_eq_abs] using le_of_tendsto_of_tendsto h1 h2 (Eventually.of_forall fun s ↦
    by simp only [slope, vsub_eq_sub, norm_smul, Real.norm_eq_abs]
       exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le (x s) (x t)) (abs_nonneg _))

/-- One-sided bound on the derivative of the norm of a differentiable curve: if `x : ℝ → X` has
derivative `v` at `t` and `s ↦ ‖x s‖` is differentiable at `t`, then
`deriv (fun s ↦ ‖x s‖) t ≤ ‖v‖`. -/
theorem deriv_norm_le_of_hasDerivAt
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {x : ℝ → X} {v : X} {t : ℝ}
    (hx : HasDerivAt x v t) (hdiff : DifferentiableAt ℝ (fun s ↦ ‖x s‖) t) :
    deriv (fun s ↦ ‖x s‖) t ≤ ‖v‖ :=
  (le_abs_self _).trans (abs_deriv_norm_le_of_hasDerivAt hx hdiff)

/-- Algebraic equivalence between the integrating-factor inequality
`e^{-Ct} dₜ - e^{-Ca} d₀ ≤ ∫_a^t e^{-Cs} ϕ(s) ds` and the solved Gronwall form
`dₜ ≤ e^{C|t - a|} d₀ + e^{C|t - a|} ∫_a^t e^{-C|s - a|} ϕ(s) ds` for `a ≤ t`. -/
theorem exp_neg_mul_sub_le_integral_iff {a t d₀ dₜ C : ℝ} {ϕ : ℝ → ℝ} (hat : a ≤ t) :
    Real.exp (-C * t) * dₜ - Real.exp (-C * a) * d₀ ≤ ∫ s in a..t, Real.exp (-C * s) * ϕ s ↔
      dₜ ≤ Real.exp (C * |t - a|) * d₀ +
        Real.exp (C * |t - a|) * ∫ s in a..t, Real.exp (-C * |s - a|) * ϕ s := by
  have hint_eq : (∫ s in a..t, Real.exp (-C * |s - a|) * ϕ s) =
      Real.exp (C * a) * ∫ s in a..t, Real.exp (-C * s) * ϕ s := by
    rw [← intervalIntegral.integral_const_mul]; refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le hat] at hs; rw [abs_of_nonneg (sub_nonneg.mpr hs.1), ← mul_assoc, ← Real.exp_add]
    congr 2; ring
  rw [abs_of_nonneg (sub_nonneg.mpr hat), hint_eq, sub_le_iff_le_add']
  have hexp_pos : 0 < Real.exp (C * t) := Real.exp_pos (C * t)
  have h1 : Real.exp (C * (t - a)) * d₀ = Real.exp (C * t) * (Real.exp (-C * a) * d₀) := by
    rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
  have h2 : Real.exp (C * (t - a)) * (Real.exp (C * a) * ∫ s in a..t, Real.exp (-C * s) * ϕ s) =
      Real.exp (C * t) * ∫ s in a..t, Real.exp (-C * s) * ϕ s := by
    rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
  have h3 : dₜ = Real.exp (C * t) * (Real.exp (-C * t) * dₜ) := by
    rw [← mul_assoc, ← Real.exp_add, show C * t + -C * t = 0 by ring, Real.exp_zero, one_mul]
  rw [h1, h2, ← mul_add]
  exact ⟨fun hle ↦ h3 ▸ mul_le_mul_of_nonneg_left hle hexp_pos.le,
    fun hle ↦ le_of_mul_le_mul_left (h3 ▸ hle) hexp_pos⟩

/-- Integrating-factor differential inequality proved directly via absolute continuity,
almost-everywhere differentiability of `t ↦ ‖u t‖`, and the Fundamental Theorem of Calculus for the
product `e^{-Cs} ‖u s‖`: if `u : ℝ → X` has continuous within-interval derivative `u'` on `[a, b]`
satisfying `‖u' s‖ ≤ ϕ s + C * ‖u s‖` on `(a, b)`, then
`e^{-Ct} ‖u t‖ - e^{-Ca} ‖u a‖ ≤ ∫_a^t e^{-Cs} ϕ(s) ds` for every `t ∈ [a, b]`. -/
theorem exp_neg_mul_norm_sub_le_integral_of_continuousOn_deriv
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {a b C : ℝ} {u u' : ℝ → X}
    {ϕ : ℝ → ℝ} (hu' : ∀ s ∈ Icc a b, HasDerivWithinAt u (u' s) (Icc a b) s)
    (hu'_cont : ContinuousOn u' (Icc a b)) (hϕ_cont : ContinuousOn ϕ (Icc a b))
    (hbound : ∀ s ∈ Ioo a b, ‖u' s‖ ≤ ϕ s + C * ‖u s‖) :
    ∀ t ∈ Icc a b,
      Real.exp (-C * t) * ‖u t‖ - Real.exp (-C * a) * ‖u a‖ ≤
        ∫ s in a..t, Real.exp (-C * s) * ϕ s := by
  intro t ht; rcases ht.1.eq_or_lt with rfl | hat; · simp
  have hab : a ≤ b := ht.1.trans ht.2
  have hac_norm : AbsolutelyContinuousOnInterval (fun s ↦ ‖u s‖) a t :=
    (absolutelyContinuousOnInterval_norm_of_hasDerivWithinAt hab hu' hu'_cont).mono
      (by rw [uIcc_of_le hat.le, uIcc_of_le hab]; exact Icc_subset_Icc_right ht.2)
  have hac_exp : AbsolutelyContinuousOnInterval (fun s ↦ Real.exp (-C * s)) a t :=
    (by fun_prop : ContDiff ℝ 1 (fun s : ℝ ↦ Real.exp (-C * s))
      ).contDiffOn.absolutelyContinuousOnInterval
  rw [← AbsolutelyContinuousOnInterval.integral_deriv_mul_eq_sub hac_exp hac_norm]
  refine intervalIntegral.integral_mono_ae_restrict hat.le
    ((hac_exp.intervalIntegrable_deriv.mul_continuousOn hac_norm.continuousOn).add
      (hac_norm.intervalIntegrable_deriv.continuousOn_mul hac_exp.continuousOn))
    ((((by fun_prop : Continuous fun s ↦ Real.exp (-C * s)).continuousOn).mul
      (hϕ_cont.mono (Icc_subset_Icc_right ht.2))).intervalIntegrable_of_Icc hat.le) ?_
  rw [Filter.EventuallyLE, ← restrict_Ioo_eq_restrict_Icc, ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [hac_norm.ae_differentiableAt] with s hs_diff hs_mem
  have hs_Ioo_ab : s ∈ Ioo a b := ⟨hs_mem.1, hs_mem.2.trans_le ht.2⟩
  have hs_uIcc_at : s ∈ uIcc a t := by rw [uIcc_of_le hat.le]; exact Ioo_subset_Icc_self hs_mem
  have hu_at : HasDerivAt u (u' s) s :=
    (hu' s (Ioo_subset_Icc_self hs_Ioo_ab)).hasDerivAt (Icc_mem_nhds hs_Ioo_ab.1 hs_Ioo_ab.2)
  have hd_norm : deriv (fun r ↦ ‖u r‖) s ≤ ϕ s + C * ‖u s‖ :=
    (deriv_norm_le_of_hasDerivAt hu_at (hs_diff hs_uIcc_at)).trans (hbound s hs_Ioo_ab)
  have hd_exp : deriv (fun r ↦ Real.exp (-C * r)) s = -C * Real.exp (-C * s) := by
    have h1 : HasDerivAt (fun r : ℝ ↦ -C * r) (-C) s := by
      simpa using (hasDerivAt_id s).const_mul (-C)
    simpa only [mul_comm (Real.exp (-C * s)) (-C)] using h1.exp.deriv
  change deriv (fun r ↦ Real.exp (-C * r)) s * ‖u s‖ +
    Real.exp (-C * s) * deriv (fun r ↦ ‖u r‖) s ≤ Real.exp (-C * s) * ϕ s
  rw [hd_exp]; nlinarith [(Real.exp_pos (-C * s)).le]

private lemma frequently_slope_exp_neg_mul_norm_lt
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {C s r : ℝ} {u : ℝ → X} {v : X}
    {ϕs : ℝ} (hu_deriv : HasDerivWithinAt u v (Ici s) s) (hbound : ‖v‖ ≤ ϕs + C * ‖u s‖)
    (hr : Real.exp (-C * s) * ϕs < r) :
    ∃ᶠ z in 𝓝[>] s, slope (fun τ ↦ Real.exp (-C * τ) * ‖u τ‖) s z < r := by
  have hu_slope : Tendsto (fun z ↦ ‖slope u s z‖) (𝓝[>] s) (𝓝 ‖v‖) := by
    have ht := hasDerivWithinAt_iff_tendsto_slope.mp hu_deriv
    rw [show Ici s \ ({s} : Set ℝ) = Ioi s by ext; simp [lt_iff_le_and_ne]] at ht
    exact (continuous_norm.tendsto v).comp ht
  have hexp_deriv : HasDerivAt (fun τ : ℝ ↦ Real.exp (-C * τ)) (-C * Real.exp (-C * s)) s := by
    have h1 : HasDerivAt (fun τ : ℝ ↦ -C * τ) (-C) s := by
      simpa using (hasDerivAt_id s).const_mul (-C)
    simpa only [mul_comm (Real.exp (-C * s)) (-C)] using h1.exp
  have hupper_tendsto : Tendsto
      (fun z ↦ Real.exp (-C * z) * ‖slope u s z‖ + slope (fun τ ↦ Real.exp (-C * τ)) s z * ‖u s‖)
      (𝓝[>] s) (𝓝 (Real.exp (-C * s) * ‖v‖ + (-C * Real.exp (-C * s)) * ‖u s‖)) :=
    ((((by fun_prop : Continuous fun z ↦ Real.exp (-C * z)).tendsto s).mono_left
      nhdsWithin_le_nhds).mul hu_slope).add
      (((hasDerivAt_iff_tendsto_slope.mp hexp_deriv).mono_left (nhdsGT_le_nhdsNE s)).mul_const _)
  have hlim_lt : Real.exp (-C * s) * ‖v‖ + (-C * Real.exp (-C * s)) * ‖u s‖ < r := by
    nlinarith [Real.exp_pos (-C * s)]
  refine Eventually.frequently ?_
  filter_upwards [self_mem_nhdsWithin, hupper_tendsto.eventually (gt_mem_nhds hlim_lt)]
    with z (hz : s < z) hz_lt
  have hzs_inv : 0 ≤ (z - s)⁻¹ := inv_nonneg.mpr (sub_pos.mpr hz).le
  refine (?_ : slope (fun τ ↦ Real.exp (-C * τ) * ‖u τ‖) s z ≤ _).trans_lt hz_lt
  simp only [slope, vsub_eq_sub, smul_eq_mul]
  rw [show Real.exp (-C * z) * ‖u z‖ - Real.exp (-C * s) * ‖u s‖ =
    Real.exp (-C * z) * (‖u z‖ - ‖u s‖) + (Real.exp (-C * z) - Real.exp (-C * s)) * ‖u s‖ by ring,
    mul_add]
  refine add_le_add ?_ (by ring_nf; exact le_rfl)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hzs_inv]
  calc (z - s)⁻¹ * (Real.exp (-C * z) * (‖u z‖ - ‖u s‖))
    _ = Real.exp (-C * z) * ((z - s)⁻¹ * (‖u z‖ - ‖u s‖)) := by ring
    _ ≤ Real.exp (-C * z) * ((z - s)⁻¹ * ‖u z - u s‖) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (norm_sub_norm_le (u z) (u s)) hzs_inv) (Real.exp_pos _).le

/-- Integrating-factor differential inequality under right derivatives: if `u : ℝ → X` is continuous
on `[a, b]`, has right derivative `u' t` at every `t ∈ [a, b)` satisfying
`‖u' t‖ ≤ ϕ t + C * ‖u t‖`, and `ϕ` is continuous on `[a, b]`, then for all `t ∈ [a, b]`,
`e^{-Ct} ‖u t‖ - e^{-Ca} ‖u a‖ ≤ ∫_a^t e^{-Cs} ϕ(s) ds`. -/
theorem exp_neg_mul_norm_sub_le_integral_of_hasDerivWithinAt_right
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {a b C : ℝ} {u u' : ℝ → X}
    {ϕ : ℝ → ℝ} (hu_cont : ContinuousOn u (Icc a b))
    (hu_deriv : ∀ t ∈ Ico a b, HasDerivWithinAt u (u' t) (Ici t) t)
    (hϕ_cont : ContinuousOn ϕ (Icc a b))
    (hbound : ∀ t ∈ Ico a b, ‖u' t‖ ≤ ϕ t + C * ‖u t‖) :
    ∀ t ∈ Icc a b,
      Real.exp (-C * t) * ‖u t‖ - Real.exp (-C * a) * ‖u a‖ ≤
        ∫ s in a..t, Real.exp (-C * s) * ϕ s := by
  intro t ht; have hab : a ≤ b := ht.1.trans ht.2
  let θ : ℝ → ℝ := fun s ↦ Real.exp (-C * s) * ϕ (projIcc a b hab s)
  have hθ_cont : Continuous θ := (by fun_prop : Continuous fun s : ℝ ↦ Real.exp (-C * s)).mul
    (hϕ_cont.comp_continuous (continuous_subtype_val.comp (continuous_projIcc (h := hab)))
      fun s ↦ (projIcc a b hab s).2)
  let B : ℝ → ℝ := fun s ↦ Real.exp (-C * a) * ‖u a‖ + ∫ τ in a..s, θ τ
  have hB_deriv : ∀ s : ℝ, HasDerivAt B (θ s) s := fun s ↦
    (hθ_cont.integral_hasStrictDerivAt a s).hasDerivAt.const_add _
  have hle : Real.exp (-C * t) * ‖u t‖ ≤ B t :=
    image_le_of_liminf_slope_right_le_deriv_boundary
      (((by fun_prop : Continuous fun s : ℝ ↦ Real.exp (-C * s)).continuousOn).mul hu_cont.norm)
      (by simp [B]) (fun s _ ↦ (hB_deriv s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hB_deriv s).hasDerivWithinAt)
      (fun s hs r hr ↦ frequently_slope_exp_neg_mul_norm_lt (hu_deriv s hs) (hbound s hs)
        (by simpa [θ, projIcc_of_mem hab (Ico_subset_Icc_self hs)] using hr)) ht
  have hint_congr : (∫ τ in a..t, θ τ) = ∫ τ in a..t, Real.exp (-C * τ) * ϕ τ :=
    intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le ht.1] at hs; simp [θ, projIcc_of_mem hab ⟨hs.1, hs.2.trans ht.2⟩]
  linarith [hle, hint_congr]

/-- Solved Gronwall bound under right derivatives: if `u : ℝ → X` is continuous on `[a, b]`, has
right derivative `u' t` at every `t ∈ [a, b)` satisfying `‖u' t‖ ≤ ϕ t + C * ‖u t‖`, and `ϕ` is
continuous on `[a, b]`, then for all `t ∈ [a, b]`,
`‖u t‖ ≤ e^{C|t - a|} ‖u a‖ + e^{C|t - a|} ∫_a^t e^{-C|s - a|} ϕ(s) ds`. -/
theorem norm_le_exp_mul_add_integral_of_hasDerivWithinAt_right
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {a b C : ℝ} {u u' : ℝ → X}
    {ϕ : ℝ → ℝ} (hu_cont : ContinuousOn u (Icc a b))
    (hu_deriv : ∀ t ∈ Ico a b, HasDerivWithinAt u (u' t) (Ici t) t)
    (hϕ_cont : ContinuousOn ϕ (Icc a b))
    (hbound : ∀ t ∈ Ico a b, ‖u' t‖ ≤ ϕ t + C * ‖u t‖) :
    ∀ t ∈ Icc a b,
      ‖u t‖ ≤ Real.exp (C * |t - a|) * ‖u a‖ +
        Real.exp (C * |t - a|) * ∫ s in a..t, Real.exp (-C * |s - a|) * ϕ s := fun t ht ↦
  (exp_neg_mul_sub_le_integral_iff ht.1).mp
    (exp_neg_mul_norm_sub_le_integral_of_hasDerivWithinAt_right hu_cont hu_deriv hϕ_cont hbound
      t ht)

/-! ### 2. The Two-ODE Gronwall Inequality -/

/-- **The Gronwall Inequality**: let `X` be a real normed space, `U ⊆ X`, and `y, z : ℝ → X` curves
mapping `[a, b]` into `U` and solving `y'(t) = f(t, y(t))` with `y(a) = y₀` and `z'(t) = g(t, z(t))`
with `z(a) = z₀` within `[a, b]`. If `g(t, ·)` satisfies the Lipschitz bound
`‖g(t, x₂) - g(t, x₁)‖ ≤ C ‖x₂ - x₁‖` on `U` and `‖f(t, y(t)) - g(t, y(t))‖ ≤ ϕ(t)` on `[a, b]` for
a function `ϕ` continuous on `[a, b]`, then for every `t ∈ [a, b]`,
`‖y(t) - z(t)‖ ≤ e^{C|t - a|} ‖y₀ - z₀‖ + e^{C|t - a|} ∫_a^t e^{-C|s - a|} ϕ(s) ds`. -/
theorem gronwall_inequality {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : Set X} {a b C : ℝ} {f g : ℝ → X → X} {y z : ℝ → X} {y₀ z₀ : X} {ϕ : ℝ → ℝ}
    (hy_mem : MapsTo y (Icc a b) U) (hz_mem : MapsTo z (Icc a b) U)
    (hy_deriv : ∀ t ∈ Icc a b, HasDerivWithinAt y (f t (y t)) (Icc a b) t) (hy_init : y a = y₀)
    (hz_deriv : ∀ t ∈ Icc a b, HasDerivWithinAt z (g t (z t)) (Icc a b) t) (hz_init : z a = z₀)
    (hg_lip : ∀ t ∈ Icc a b, ∀ x₁ ∈ U, ∀ x₂ ∈ U, ‖g t x₂ - g t x₁‖ ≤ C * ‖x₂ - x₁‖)
    (hϕ_cont : ContinuousOn ϕ (Icc a b))
    (hfg : ∀ t ∈ Icc a b, ‖f t (y t) - g t (y t)‖ ≤ ϕ t) :
    ∀ t ∈ Icc a b,
      ‖y t - z t‖ ≤ Real.exp (C * |t - a|) * ‖y₀ - z₀‖ +
        Real.exp (C * |t - a|) * ∫ s in a..t, Real.exp (-C * |s - a|) * ϕ s := by
  intro t ht
  have hy_cont : ContinuousOn y (Icc a b) := fun s hs ↦ (hy_deriv s hs).continuousWithinAt
  have hz_cont : ContinuousOn z (Icc a b) := fun s hs ↦ (hz_deriv s hs).continuousWithinAt
  have hright : ∀ s ∈ Ico a b,
      HasDerivWithinAt (fun r ↦ y r - z r) (f s (y s) - g s (z s)) (Ici s) s := fun s hs ↦
    ((hy_deriv s (Ico_subset_Icc_self hs)).sub
      (hz_deriv s (Ico_subset_Icc_self hs))).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hs)
  have hbound : ∀ s ∈ Ico a b, ‖f s (y s) - g s (z s)‖ ≤ ϕ s + C * ‖y s - z s‖ := fun s hs ↦ by
    have hs' : s ∈ Icc a b := Ico_subset_Icc_self hs
    rw [show f s (y s) - g s (z s) = (f s (y s) - g s (y s)) + (g s (y s) - g s (z s)) by abel]
    exact (norm_add_le _ _).trans (add_le_add (hfg s hs') (hg_lip s hs' _ (hz_mem hs') _
      (hy_mem hs')))
  simpa only [hy_init, hz_init] using norm_le_exp_mul_add_integral_of_hasDerivWithinAt_right
    (hy_cont.fun_sub hz_cont) hright hϕ_cont hbound t ht

/-- Interior-derivative version of the two-ODE Gronwall inequality: if `y` and `z` are continuous on
`[a, b]` with `y(a) = y₀` and `z(a) = z₀`, map the open interval `(a, b)` into `U`, and satisfy the
differential equations, Lipschitz condition on `g`, and discrepancy bound against `ϕ` at interior
points `(a, b)`, then the Gronwall estimate holds on all of `[a, b]`. -/
theorem gronwall_inequality_of_hasDerivAt_Ioo {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : Set X} {a b C : ℝ} {f g : ℝ → X → X} {y z : ℝ → X} {y₀ z₀ : X} {ϕ : ℝ → ℝ}
    (hy_cont : ContinuousOn y (Icc a b)) (hz_cont : ContinuousOn z (Icc a b))
    (hy_mem : MapsTo y (Ioo a b) U) (hz_mem : MapsTo z (Ioo a b) U)
    (hy_deriv : ∀ t ∈ Ioo a b, HasDerivAt y (f t (y t)) t) (hy_init : y a = y₀)
    (hz_deriv : ∀ t ∈ Ioo a b, HasDerivAt z (g t (z t)) t) (hz_init : z a = z₀)
    (hg_lip : ∀ t ∈ Ioo a b, ∀ x₁ ∈ U, ∀ x₂ ∈ U, ‖g t x₂ - g t x₁‖ ≤ C * ‖x₂ - x₁‖)
    (hϕ_cont : ContinuousOn ϕ (Icc a b))
    (hfg : ∀ t ∈ Ioo a b, ‖f t (y t) - g t (y t)‖ ≤ ϕ t) :
    ∀ t ∈ Icc a b,
      ‖y t - z t‖ ≤ Real.exp (C * |t - a|) * ‖y₀ - z₀‖ +
        Real.exp (C * |t - a|) * ∫ s in a..t, Real.exp (-C * |s - a|) * ϕ s := by
  intro t ht
  by_cases hab : a < b
  · refine (exp_neg_mul_sub_le_integral_iff ht.1).mp ?_
    let θ : ℝ → ℝ := fun s ↦ Real.exp (-C * s) * ϕ (projIcc a b hab.le s)
    have hθ_cont : Continuous θ :=
      (by fun_prop : Continuous fun s : ℝ ↦ Real.exp (-C * s)).mul
        (hϕ_cont.comp_continuous (continuous_subtype_val.comp (continuous_projIcc (h := hab.le)))
          fun s ↦ (projIcc a b hab.le s).2)
    have hint_sub : ∀ c ∈ Ioo a b, ∀ d ∈ Ioo a b, c ≤ d →
        Real.exp (-C * d) * ‖y d - z d‖ - Real.exp (-C * c) * ‖y c - z c‖ ≤ ∫ s in c..d, θ s :=
      fun c hc d hd hcd ↦ by
        have hsub : Icc c d ⊆ Ioo a b := fun s hs ↦ ⟨hc.1.trans_le hs.1, hs.2.trans_lt hd.2⟩
        have hsub_cl : Icc c d ⊆ Icc a b := hsub.trans Ioo_subset_Icc_self
        refine (exp_neg_mul_norm_sub_le_integral_of_hasDerivWithinAt_right
          ((hy_cont.sub hz_cont).mono hsub_cl)
          (fun s hs ↦ ((hy_deriv s (hsub (Ico_subset_Icc_self hs))).sub
            (hz_deriv s (hsub (Ico_subset_Icc_self hs)))).hasDerivWithinAt)
          (hϕ_cont.mono hsub_cl)
          (fun s hs ↦ by
            have hs' : s ∈ Ioo a b := hsub (Ico_subset_Icc_self hs)
            rw [show f s (y s) - g s (z s) = (f s (y s) - g s (y s)) + (g s (y s) - g s (z s))
              by abel]
            exact (norm_add_le _ _).trans (add_le_add (hfg s hs')
              (hg_lip s hs' _ (hz_mem hs') _ (hy_mem hs')))) d ⟨hcd, le_rfl⟩).trans_eq ?_
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [uIcc_of_le hcd] at hs
        simp [θ, projIcc_of_mem hab.le (hsub_cl hs)]
    have hprim_cont : Continuous (fun s ↦ ∫ τ in a..s, θ τ) :=
      intervalIntegral.continuous_primitive (fun p q ↦ hθ_cont.intervalIntegrable p q) a
    have hfrom_a : ∀ d ∈ Ioo a b,
        Real.exp (-C * d) * ‖y d - z d‖ - Real.exp (-C * a) * ‖y₀ - z₀‖ ≤ ∫ s in a..d, θ s :=
      fun d hd ↦ by
        have hacl : a ∈ closure (Ioo a d) := by rw [closure_Ioo hd.1.ne]; exact ⟨le_rfl, hd.1.le⟩
        have hL_cont : ContinuousOn
            (fun c ↦ Real.exp (-C * d) * ‖y d - z d‖ - Real.exp (-C * c) * ‖y c - z c‖) (Icc a b) :=
          continuousOn_const.sub (((by fun_prop : Continuous fun c ↦ Real.exp (-C * c)).continuousOn
            ).mul (hy_cont.sub hz_cont).norm)
        have hR_cont : Continuous (fun c ↦ ∫ s in c..d, θ s) := by
          have hEq : (fun c ↦ ∫ s in c..d, θ s) =
              fun c ↦ (∫ s in a..d, θ s) - ∫ s in a..c, θ s := funext fun c ↦ by
            rw [← intervalIntegral.integral_add_adjacent_intervals
              (hθ_cont.intervalIntegrable a c) (hθ_cont.intervalIntegrable c d),
              add_sub_cancel_left]
          exact hEq ▸ continuous_const.sub hprim_cont
        simpa only [hy_init, hz_init] using ContinuousWithinAt.closure_le hacl
          ((hL_cont a ⟨le_rfl, hab.le⟩).mono ((Ioo_subset_Ioo_right hd.2.le).trans
            Ioo_subset_Icc_self)) hR_cont.continuousWithinAt
          (fun c hc ↦ hint_sub c ⟨hc.1, hc.2.trans hd.2⟩ d hd hc.2.le)
    have htcl : t ∈ closure (Ioo a b) := by rwa [closure_Ioo hab.ne]
    have hL2_cont : ContinuousOn
        (fun d ↦ Real.exp (-C * d) * ‖y d - z d‖ - Real.exp (-C * a) * ‖y₀ - z₀‖) (Icc a b) :=
      (((by fun_prop : Continuous fun d ↦ Real.exp (-C * d)).continuousOn).mul
        (hy_cont.sub hz_cont).norm).sub continuousOn_const
    refine (ContinuousWithinAt.closure_le htcl ((hL2_cont t ht).mono Ioo_subset_Icc_self)
      hprim_cont.continuousWithinAt hfrom_a).trans_eq ?_
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht.1] at hs
    simp [θ, projIcc_of_mem hab.le ⟨hs.1, hs.2.trans ht.2⟩]
  · have hta : t = a := le_antisymm (ht.2.trans (not_lt.mp hab)) ht.1
    subst hta; simp [hy_init, hz_init]

/-! ### 3. Uniform Field Discrepancy Bound -/

/-- Uniform-bound specialization of the two-ODE Gronwall inequality: if `g(t, ·)` is `C`-Lipschitz
on `U` and `‖f(t, x) - g(t, x)‖ ≤ ϕ(t)` holds uniformly for all `x ∈ U` and `t ∈ [a, b]`, then any
solutions `y` of `f` and `z` of `g` on `[a, b]` in `U` satisfy
`‖y(t) - z(t)‖ ≤ e^{C|t - a|} ‖y₀ - z₀‖ + e^{C|t - a|} ∫_a^t e^{-C|s - a|} ϕ(s) ds`. -/
theorem gronwall_inequality_of_uniform_bound {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : Set X} {a b C : ℝ} {f g : ℝ → X → X} {y z : ℝ → X} {y₀ z₀ : X} {ϕ : ℝ → ℝ}
    (hy_mem : MapsTo y (Icc a b) U) (hz_mem : MapsTo z (Icc a b) U)
    (hy_deriv : ∀ t ∈ Icc a b, HasDerivWithinAt y (f t (y t)) (Icc a b) t) (hy_init : y a = y₀)
    (hz_deriv : ∀ t ∈ Icc a b, HasDerivWithinAt z (g t (z t)) (Icc a b) t) (hz_init : z a = z₀)
    (hg_lip : ∀ t ∈ Icc a b, ∀ x₁ ∈ U, ∀ x₂ ∈ U, ‖g t x₂ - g t x₁‖ ≤ C * ‖x₂ - x₁‖)
    (hϕ_cont : ContinuousOn ϕ (Icc a b))
    (hfg_unif : ∀ t ∈ Icc a b, ∀ x ∈ U, ‖f t x - g t x‖ ≤ ϕ t) :
    ∀ t ∈ Icc a b,
      ‖y t - z t‖ ≤ Real.exp (C * |t - a|) * ‖y₀ - z₀‖ +
        Real.exp (C * |t - a|) * ∫ s in a..t, Real.exp (-C * |s - a|) * ϕ s :=
  gronwall_inequality hy_mem hz_mem hy_deriv hy_init hz_deriv hz_init hg_lip hϕ_cont
    fun t ht ↦ hfg_unif t ht (y t) (hy_mem ht)

/-! ### 4. Non-Lipschitz ODE Estimates via a Nearby Lipschitz ODE -/

/-- Same-initial-value comparison against a Lipschitz reference equation: if `y` solves a possibly
non-Lipschitz equation `y'(t) = f(t, y(t))` with `y(a) = y₀` and `z` solves a `C`-Lipschitz equation
`z'(t) = g(t, z(t))` with the same initial condition `z(a) = y₀`, then
`‖y(t) - z(t)‖ ≤ e^{C|t - a|} ∫_a^t e^{-C|s - a|} ϕ(s) ds` on `[a, b]`. -/
theorem gronwall_inequality_same_init {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : Set X} {a b C : ℝ} {f g : ℝ → X → X} {y z : ℝ → X} {y₀ : X} {ϕ : ℝ → ℝ}
    (hy_mem : MapsTo y (Icc a b) U) (hz_mem : MapsTo z (Icc a b) U)
    (hy_deriv : ∀ t ∈ Icc a b, HasDerivWithinAt y (f t (y t)) (Icc a b) t) (hy_init : y a = y₀)
    (hz_deriv : ∀ t ∈ Icc a b, HasDerivWithinAt z (g t (z t)) (Icc a b) t) (hz_init : z a = y₀)
    (hg_lip : ∀ t ∈ Icc a b, ∀ x₁ ∈ U, ∀ x₂ ∈ U, ‖g t x₂ - g t x₁‖ ≤ C * ‖x₂ - x₁‖)
    (hϕ_cont : ContinuousOn ϕ (Icc a b))
    (hfg : ∀ t ∈ Icc a b, ‖f t (y t) - g t (y t)‖ ≤ ϕ t) :
    ∀ t ∈ Icc a b,
      ‖y t - z t‖ ≤ Real.exp (C * |t - a|) * ∫ s in a..t, Real.exp (-C * |s - a|) * ϕ s := by
  intro t ht
  simpa only [sub_self, norm_zero, mul_zero, zero_add] using
    gronwall_inequality hy_mem hz_mem hy_deriv hy_init hz_deriv hz_init hg_lip hϕ_cont hfg t ht

/-- Gronwall bound for two solutions of a possibly non-Lipschitz differential equation `f` in terms
of the Lipschitz constant `C` of a nearby vector field `g` on `U`: if `y` and `y₁` solve
`y' = f(t, y)` and `y₁' = f(t, y₁)` on `[a, b]` in `U` with `y(a) = y₀` and `y₁(a) = y₁₀`, while
`g(t, ·)` is `C`-Lipschitz on `U` with `‖f(t, x) - g(t, x)‖ ≤ ϕ(t)` for all `x ∈ U`, then
`‖y(t) - y₁(t)‖ ≤ e^{C|t - a|} ‖y₀ - y₁₀‖ + 2 e^{C|t - a|} ∫_a^t e^{-C|s - a|} ϕ(s) ds`
without requiring an auxiliary solution of `g` to remain inside `U`. -/
theorem gronwall_inequality_nearby_lipschitz {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : Set X} {a b C : ℝ} {f g : ℝ → X → X} {y y₁ : ℝ → X} {y₀ y₁₀ : X} {ϕ : ℝ → ℝ}
    (hy_mem : MapsTo y (Icc a b) U) (hy₁_mem : MapsTo y₁ (Icc a b) U)
    (hy_deriv : ∀ t ∈ Icc a b, HasDerivWithinAt y (f t (y t)) (Icc a b) t) (hy_init : y a = y₀)
    (hy₁_deriv : ∀ t ∈ Icc a b, HasDerivWithinAt y₁ (f t (y₁ t)) (Icc a b) t)
    (hy₁_init : y₁ a = y₁₀)
    (hg_lip : ∀ t ∈ Icc a b, ∀ x₁ ∈ U, ∀ x₂ ∈ U, ‖g t x₂ - g t x₁‖ ≤ C * ‖x₂ - x₁‖)
    (hϕ_cont : ContinuousOn ϕ (Icc a b))
    (hfg_unif : ∀ t ∈ Icc a b, ∀ x ∈ U, ‖f t x - g t x‖ ≤ ϕ t) :
    ∀ t ∈ Icc a b,
      ‖y t - y₁ t‖ ≤ Real.exp (C * |t - a|) * ‖y₀ - y₁₀‖ +
        2 * Real.exp (C * |t - a|) * ∫ s in a..t, Real.exp (-C * |s - a|) * ϕ s := by
  intro t ht
  have hy_cont : ContinuousOn y (Icc a b) := fun s hs ↦ (hy_deriv s hs).continuousWithinAt
  have hy₁_cont : ContinuousOn y₁ (Icc a b) := fun s hs ↦ (hy₁_deriv s hs).continuousWithinAt
  have hright : ∀ s ∈ Ico a b,
      HasDerivWithinAt (fun r ↦ y r - y₁ r) (f s (y s) - f s (y₁ s)) (Ici s) s := fun s hs ↦
    ((hy_deriv s (Ico_subset_Icc_self hs)).sub
      (hy₁_deriv s (Ico_subset_Icc_self hs))).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hs)
  have hbound : ∀ s ∈ Ico a b, ‖f s (y s) - f s (y₁ s)‖ ≤ 2 * ϕ s + C * ‖y s - y₁ s‖ :=
    fun s hs ↦ by
      have hs' : s ∈ Icc a b := Ico_subset_Icc_self hs
      rw [show f s (y s) - f s (y₁ s) =
        (f s (y s) - g s (y s)) + (g s (y s) - g s (y₁ s)) + (g s (y₁ s) - f s (y₁ s)) by abel]
      have h1 := hfg_unif s hs' (y s) (hy_mem hs')
      have h2 := hg_lip s hs' (y₁ s) (hy₁_mem hs') (y s) (hy_mem hs')
      have h3 : ‖g s (y₁ s) - f s (y₁ s)‖ ≤ ϕ s :=
        norm_sub_rev (g s (y₁ s)) (f s (y₁ s)) ▸ hfg_unif s hs' (y₁ s) (hy₁_mem hs')
      linarith [(norm_add_le ((f s (y s) - g s (y s)) + (g s (y s) - g s (y₁ s)))
        (g s (y₁ s) - f s (y₁ s))).trans (add_le_add_left (norm_add_le _ _) _)]
  have hgr := norm_le_exp_mul_add_integral_of_hasDerivWithinAt_right
    (hy_cont.fun_sub hy₁_cont) hright (continuousOn_const.fun_mul hϕ_cont) hbound t ht
  have hint_two : (∫ s in a..t, Real.exp (-C * |s - a|) * (2 * ϕ s)) =
      2 * ∫ s in a..t, Real.exp (-C * |s - a|) * ϕ s := by
    rw [show (fun s ↦ Real.exp (-C * |s - a|) * (2 * ϕ s)) =
      fun s ↦ 2 * (Real.exp (-C * |s - a|) * ϕ s) from funext fun _ ↦ by ring,
      intervalIntegral.integral_const_mul]
  rw [hy_init, hy₁_init, hint_two] at hgr
  linarith

/-- Triangle-inequality comparison of two solutions `y, y₁` of `f` via an auxiliary solution `z` of
a `C`-Lipschitz equation `g` on `[a, b]` in `U` with `z(a) = y₀`: assuming only the trajectory-wise
discrepancy bounds `‖f(t, y(t)) - g(t, y(t))‖ ≤ ϕ(t)` and `‖f(t, y₁(t)) - g(t, y₁(t))‖ ≤ ϕ(t)`,
both the reference-trajectory estimate for `‖y(t) - z(t)‖` and the two-solution estimate for
`‖y(t) - y₁(t)‖` hold for every `t ∈ [a, b]`. -/
theorem gronwall_inequality_nearby_lipschitz_via_aux
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : Set X} {a b C : ℝ} {f g : ℝ → X → X} {y y₁ z : ℝ → X} {y₀ y₁₀ : X} {ϕ : ℝ → ℝ}
    (hy_mem : MapsTo y (Icc a b) U) (hy₁_mem : MapsTo y₁ (Icc a b) U)
    (hz_mem : MapsTo z (Icc a b) U)
    (hy_deriv : ∀ t ∈ Icc a b, HasDerivWithinAt y (f t (y t)) (Icc a b) t) (hy_init : y a = y₀)
    (hy₁_deriv : ∀ t ∈ Icc a b, HasDerivWithinAt y₁ (f t (y₁ t)) (Icc a b) t)
    (hy₁_init : y₁ a = y₁₀)
    (hz_deriv : ∀ t ∈ Icc a b, HasDerivWithinAt z (g t (z t)) (Icc a b) t) (hz_init : z a = y₀)
    (hg_lip : ∀ t ∈ Icc a b, ∀ x₁ ∈ U, ∀ x₂ ∈ U, ‖g t x₂ - g t x₁‖ ≤ C * ‖x₂ - x₁‖)
    (hϕ_cont : ContinuousOn ϕ (Icc a b))
    (hfg_y : ∀ t ∈ Icc a b, ‖f t (y t) - g t (y t)‖ ≤ ϕ t)
    (hfg_y₁ : ∀ t ∈ Icc a b, ‖f t (y₁ t) - g t (y₁ t)‖ ≤ ϕ t) :
    ∀ t ∈ Icc a b,
      ‖y t - z t‖ ≤ Real.exp (C * |t - a|) * ∫ s in a..t, Real.exp (-C * |s - a|) * ϕ s ∧
      ‖y t - y₁ t‖ ≤ Real.exp (C * |t - a|) * ‖y₀ - y₁₀‖ +
        2 * Real.exp (C * |t - a|) * ∫ s in a..t, Real.exp (-C * |s - a|) * ϕ s := by
  intro t ht
  have hyz := gronwall_inequality_same_init hy_mem hz_mem hy_deriv hy_init hz_deriv hz_init
    hg_lip hϕ_cont hfg_y t ht
  have hy₁z := gronwall_inequality hy₁_mem hz_mem hy₁_deriv hy₁_init hz_deriv hz_init
    hg_lip hϕ_cont hfg_y₁ t ht
  rw [norm_sub_rev y₁₀ y₀] at hy₁z
  have htri : ‖y t - y₁ t‖ ≤ ‖y t - z t‖ + ‖y₁ t - z t‖ := by
    rw [norm_sub_rev (y₁ t) (z t)]
    simpa only [sub_add_sub_cancel] using norm_add_le (y t - z t) (z t - y₁ t)
  exact ⟨hyz, by linarith⟩

/-- On a Banach space `X`, when `g : ℝ → X → X` is jointly continuous on `[a, b] × X` and globally
`C`-Lipschitz in space, the auxiliary initial value problem `z'(t) = g(t, z(t))`, `z(a) = y₀`
possesses a unique solution on `[a, b]` given by `ODE.nonautFlow g a b a y₀`, and any solution `y`
of `y'(t) = f(t, y(t))` on `[a, b]` with `y(a) = y₀` and `‖f(t, y(t)) - g(t, y(t))‖ ≤ ϕ(t)` obeys
`‖y(t) - ODE.nonautFlow g a b a y₀ t‖ ≤ e^{C|t - a|} ∫_a^t e^{-C|s - a|} ϕ(s) ds`. -/
theorem existsUnique_aux_and_norm_sub_le_of_global_lipschitz
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {a b C : ℝ} {f g : ℝ → X → X} {y : ℝ → X} {y₀ : X} {ϕ : ℝ → ℝ} (hab : a ≤ b)
    (hy_deriv : ∀ t ∈ Icc a b, HasDerivWithinAt y (f t (y t)) (Icc a b) t) (hy_init : y a = y₀)
    (hg_cont : ContinuousOn (Function.uncurry g) (Icc a b ×ˢ univ))
    (hg_lip : ∀ t ∈ Icc a b, ∀ x₁ x₂ : X, ‖g t x₂ - g t x₁‖ ≤ C * ‖x₂ - x₁‖)
    (hϕ_cont : ContinuousOn ϕ (Icc a b))
    (hfg : ∀ t ∈ Icc a b, ‖f t (y t) - g t (y t)‖ ≤ ϕ t) :
    ODE.nonautFlow g a b a y₀ a = y₀ ∧
      (∀ t ∈ Icc a b, HasDerivWithinAt (ODE.nonautFlow g a b a y₀)
        (g t (ODE.nonautFlow g a b a y₀ t)) (Icc a b) t) ∧
      (∀ z : ℝ → X, ContinuousOn z (Icc a b) → z a = y₀ →
        (∀ t ∈ Ioo a b, HasDerivAt z (g t (z t)) t) →
        EqOn z (ODE.nonautFlow g a b a y₀) (Icc a b)) ∧
      ∀ t ∈ Icc a b, ‖y t - ODE.nonautFlow g a b a y₀ t‖ ≤
        Real.exp (C * |t - a|) * ∫ s in a..t, Real.exp (-C * |s - a|) * ϕ s := by
  have ha : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hg_lip' : ∀ t ∈ Icc a b, ∀ x₁ x₂ : X, ‖g t x₁ - g t x₂‖ ≤ C * ‖x₁ - x₂‖ :=
    fun t ht x₁ x₂ ↦ hg_lip t ht x₂ x₁
  have hz_init : ODE.nonautFlow g a b a y₀ a = y₀ := ODE.nonautFlow_init g ha y₀
  have hz_deriv := fun t ht ↦ ODE.hasDerivWithinAt_nonautFlow ha hg_cont hg_lip' y₀ (t := t) ht
  exact ⟨hz_init, hz_deriv,
    fun _ hz_cont hza hz_d ↦ ODE.eq_nonautFlow_of_hasDerivAt ha hg_cont hg_lip' hz_cont hza hz_d,
    gronwall_inequality_same_init (mapsTo_univ y _) (mapsTo_univ _ _) hy_deriv hy_init
      hz_deriv hz_init (fun t ht x₁ _ x₂ _ ↦ hg_lip t ht x₁ x₂) hϕ_cont hfg⟩

/-! ### 5. Standard Homogeneous Gronwall Inequality and IVP Uniqueness -/

/-- **Standard Homogeneous Gronwall Inequality**: if `y, z : ℝ → X` map `[a, b]` into `U` and solve
the same `C`-Lipschitz differential equation `y'(t) = f(t, y(t))` and `z'(t) = f(t, z(t))` within
`[a, b]` with initial values `y(a) = y₀` and `z(a) = z₀`, then
`‖y(t) - z(t)‖ ≤ e^{C|t - a|} ‖y₀ - z₀‖` for all `t ∈ [a, b]`. -/
theorem gronwall_inequality_same_ode {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : Set X} {a b C : ℝ} {f : ℝ → X → X} {y z : ℝ → X} {y₀ z₀ : X}
    (hy_mem : MapsTo y (Icc a b) U) (hz_mem : MapsTo z (Icc a b) U)
    (hy_deriv : ∀ t ∈ Icc a b, HasDerivWithinAt y (f t (y t)) (Icc a b) t) (hy_init : y a = y₀)
    (hz_deriv : ∀ t ∈ Icc a b, HasDerivWithinAt z (f t (z t)) (Icc a b) t) (hz_init : z a = z₀)
    (hf_lip : ∀ t ∈ Icc a b, ∀ x₁ ∈ U, ∀ x₂ ∈ U, ‖f t x₂ - f t x₁‖ ≤ C * ‖x₂ - x₁‖) :
    ∀ t ∈ Icc a b, ‖y t - z t‖ ≤ Real.exp (C * |t - a|) * ‖y₀ - z₀‖ := fun t ht ↦ by
  simpa only [mul_zero, intervalIntegral.integral_zero, add_zero] using
    gronwall_inequality (ϕ := fun _ ↦ 0) hy_mem hz_mem hy_deriv hy_init hz_deriv hz_init hf_lip
      continuousOn_const (fun _ _ ↦ by simp) t ht

/-- Uniqueness of solutions on `[a, b]` for a `C`-Lipschitz initial value problem on `U ⊆ X`: any
two within-interval solutions `y` and `z` agreeing at the left endpoint `a` coincide throughout
`[a, b]`. -/
theorem eqOn_of_ivp_lipschitz {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : Set X} {a b C : ℝ} {f : ℝ → X → X} {y z : ℝ → X}
    (hy_mem : MapsTo y (Icc a b) U) (hz_mem : MapsTo z (Icc a b) U)
    (hy_deriv : ∀ t ∈ Icc a b, HasDerivWithinAt y (f t (y t)) (Icc a b) t)
    (hz_deriv : ∀ t ∈ Icc a b, HasDerivWithinAt z (f t (z t)) (Icc a b) t)
    (h_init : y a = z a)
    (hf_lip : ∀ t ∈ Icc a b, ∀ x₁ ∈ U, ∀ x₂ ∈ U, ‖f t x₂ - f t x₁‖ ≤ C * ‖x₂ - x₁‖) :
    EqOn y z (Icc a b) := fun t ht ↦ by
  have hle := gronwall_inequality_same_ode hy_mem hz_mem hy_deriv h_init hz_deriv rfl hf_lip t ht
  rw [sub_self, norm_zero, mul_zero] at hle
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)

/-! ### 6. Sharp Equality Attainment and Infinite-Dimensional Banach Witnesses -/

/-- Exact sharpness of the two-ODE Gronwall inequality: in any real normed space `X` containing a
unit vector `v` (`‖v‖ = 1`), for every interval `a ≤ b`, rate `C : ℝ`, initial separation `δ ≥ 0`,
and nonnegative continuous function `ϕ` on `[a, b]`, the linear-plus-forcing vector fields
`f(t, x) = C • x + ϕ(t) • v` and `g(t, x) = C • x` admit explicit solutions `y, z : ℝ → X`
with `‖y(a) - z(a)‖ = δ` achieving exact equality
`‖y(t) - z(t)‖ = e^{C|t - a|} ‖y(a) - z(a)‖ + e^{C|t - a|} ∫_a^t e^{-C|s - a|} ϕ(s) ds`
at every `t ∈ [a, b]` (with `g` being `C`-Lipschitz whenever `0 ≤ C`, and `|C|`-Lipschitz in
general). -/
theorem gronwall_inequality_sharp_equality {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {v : X} {a b C δ : ℝ} {ϕ : ℝ → ℝ} (hv : ‖v‖ = 1) (hab : a ≤ b) (hδ : 0 ≤ δ)
    (hϕ_cont : ContinuousOn ϕ (Icc a b)) (hϕ_nonneg : ∀ t ∈ Icc a b, 0 ≤ ϕ t) :
    let f : ℝ → X → X := fun t x ↦ C • x + ϕ t • v
    let g : ℝ → X → X := fun _ x ↦ C • x
    ∃ y z : ℝ → X,
      (∀ t ∈ Icc a b, HasDerivWithinAt y (f t (y t)) (Icc a b) t) ∧
      (∀ t ∈ Icc a b, HasDerivWithinAt z (g t (z t)) (Icc a b) t) ∧
      (0 ≤ C → ∀ t ∈ Icc a b, ∀ x₁ x₂ : X, ‖g t x₂ - g t x₁‖ ≤ C * ‖x₂ - x₁‖) ∧
      (∀ t ∈ Icc a b, ∀ x : X, ‖f t x - g t x‖ ≤ ϕ t) ∧ ‖y a - z a‖ = δ ∧
      ∀ t ∈ Icc a b, ‖y t - z t‖ = Real.exp (C * |t - a|) * ‖y a - z a‖ +
        Real.exp (C * |t - a|) * ∫ s in a..t, Real.exp (-C * |s - a|) * ϕ s := by
  intro f g
  let θ : ℝ → ℝ := fun s ↦ Real.exp (-C * (s - a)) * ϕ (projIcc a b hab s)
  have hθ_cont : Continuous θ :=
    (by fun_prop : Continuous fun s : ℝ ↦ Real.exp (-C * (s - a))).mul
      (hϕ_cont.comp_continuous (continuous_subtype_val.comp (continuous_projIcc (h := hab)))
        fun s ↦ (projIcc a b hab s).2)
  let α : ℝ → ℝ := fun t ↦ Real.exp (C * (t - a)) * (δ + ∫ s in a..t, θ s)
  let y : ℝ → X := fun t ↦ α t • v
  let z : ℝ → X := fun _ ↦ 0
  have hy_deriv : ∀ t ∈ Icc a b, HasDerivWithinAt y (f t (y t)) (Icc a b) t := fun t ht ↦ by
    have hexp_d : HasDerivAt (fun r : ℝ ↦ Real.exp (C * (r - a)))
        (C * Real.exp (C * (t - a))) t := by
      have h1 : HasDerivAt (fun r : ℝ ↦ C * (r - a)) C t := by
        simpa using ((hasDerivAt_id t).sub_const a).const_mul C
      simpa only [mul_comm (Real.exp (C * (t - a))) C] using h1.exp
    have hα_d : HasDerivAt α (C * α t + ϕ t) t := by
      convert hexp_d.mul ((hθ_cont.integral_hasStrictDerivAt a t).hasDerivAt.const_add δ) using 1
      have hθt : θ t = Real.exp (-C * (t - a)) * ϕ t := by simp [θ, projIcc_of_mem hab ht]
      have hexp_cancel : Real.exp (C * (t - a)) * Real.exp (-C * (t - a)) = 1 := by
        rw [← Real.exp_add, show C * (t - a) + -C * (t - a) = 0 by ring, Real.exp_zero]
      rw [hθt]
      calc C * α t + ϕ t
        _ = C * Real.exp (C * (t - a)) * (δ + ∫ s in a..t, θ s) +
            (Real.exp (C * (t - a)) * Real.exp (-C * (t - a))) * ϕ t := by
              rw [hexp_cancel, one_mul]; dsimp [α]; ring
        _ = C * Real.exp (C * (t - a)) * (δ + ∫ s in a..t, θ s) +
            Real.exp (C * (t - a)) * (Real.exp (-C * (t - a)) * ϕ t) := by ring
    convert (hα_d.smul_const v).hasDerivWithinAt using 1
    simp [f, y, add_smul, mul_smul]
  have hz_deriv : ∀ t ∈ Icc a b, HasDerivWithinAt z (g t (z t)) (Icc a b) t := fun t _ ↦ by
    simp [z, g, hasDerivWithinAt_const]
  have hg_lip : 0 ≤ C → ∀ t ∈ Icc a b, ∀ x₁ x₂ : X, ‖g t x₂ - g t x₁‖ ≤ C * ‖x₂ - x₁‖ :=
    fun hC _ _ _ _ ↦ by simp only [g, ← smul_sub, norm_smul, Real.norm_of_nonneg hC, le_rfl]
  have hfg : ∀ t ∈ Icc a b, ∀ x : X, ‖f t x - g t x‖ ≤ ϕ t := fun t ht _ ↦ by
    simp only [f, g, add_sub_cancel_left, norm_smul, hv, mul_one,
      Real.norm_of_nonneg (hϕ_nonneg t ht), le_rfl]
  have hinit_norm : ‖y a - z a‖ = δ := by simp [y, z, α, norm_smul, hv, abs_of_nonneg hδ]
  refine ⟨y, z, hy_deriv, hz_deriv, hg_lip, hfg, hinit_norm, fun t ht ↦ ?_⟩
  have hint_eq : (∫ s in a..t, θ s) = ∫ s in a..t, Real.exp (-C * |s - a|) * ϕ s :=
    intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le ht.1] at hs
      simp [θ, projIcc_of_mem hab ⟨hs.1, hs.2.trans ht.2⟩, abs_of_nonneg (sub_nonneg.mpr hs.1)]
  have hint_nonneg : 0 ≤ ∫ s in a..t, θ s := hint_eq ▸
    intervalIntegral.integral_nonneg ht.1 fun s hs ↦
      mul_nonneg (Real.exp_pos _).le (hϕ_nonneg s ⟨hs.1, hs.2.trans ht.2⟩)
  have hα_nonneg : 0 ≤ α t := mul_nonneg (Real.exp_pos _).le (add_nonneg hδ hint_nonneg)
  rw [hinit_norm, abs_of_nonneg (sub_nonneg.mpr ht.1)]
  change ‖α t • v - 0‖ = _
  rw [sub_zero, norm_smul, hv, mul_one, Real.norm_of_nonneg hα_nonneg]; dsimp [α]
  rw [hint_eq, mul_add]

/-- Standard coordinate indicator `e_k` in the Banach space `ℕ →ᵇ ℝ` of bounded sequences. -/
private noncomputable def bcfBasisVec (k : ℕ) : ℕ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
    (fun n : ℕ ↦ if n = k then (1 : ℝ) else 0) 1 (fun _ ↦ by split_ifs <;> norm_num)

@[simp]
private lemma bcfBasisVec_apply (k n : ℕ) : bcfBasisVec k n = if n = k then (1 : ℝ) else 0 := rfl

private lemma norm_bcfBasisVec (k : ℕ) : ‖bcfBasisVec k‖ = 1 :=
  le_antisymm ((BoundedContinuousFunction.norm_le zero_le_one).mpr fun n ↦ by
      simp only [bcfBasisVec_apply]; split_ifs <;> norm_num)
    (by simpa only [bcfBasisVec_apply, ↓reduceIte, Real.norm_eq_abs, abs_one] using
      (bcfBasisVec k).norm_coe_le_norm k)

private lemma linearIndependent_bcfBasisVec : LinearIndependent ℝ bcfBasisVec := by
  rw [linearIndependent_iff']; intro s c hc k hk
  have hsum : ∀ u : Finset ℕ,
      (∑ i ∈ u, c i • bcfBasisVec i) k = ∑ i ∈ u, c i * bcfBasisVec i k := fun u ↦ by
    induction u using Finset.cons_induction with
    | empty => simp
    | cons _ _ _ ih =>
      rw [Finset.sum_cons, Finset.sum_cons, FunLike.coe_add, Pi.add_apply,
        FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, ih]
  have heval : (∑ i ∈ s, c i • bcfBasisVec i) k = 0 := by rw [hc]; rfl
  rw [hsum s] at heval
  simpa only [bcfBasisVec_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, hk, ↓reduceIte]
    using heval

private lemma not_finiteDimensional_bcf : ¬ FiniteDimensional ℝ (ℕ →ᵇ ℝ) := fun _ ↦ by
  let emb : (ℕ →₀ ℝ) →ₗ[ℝ] (ℕ →ᵇ ℝ) := Finsupp.linearCombination ℝ bcfBasisVec
  have hinj : Function.Injective emb := fun l₁ l₂ h ↦
    sub_eq_zero.mp (linearIndependent_iff.mp linearIndependent_bcfBasisVec (l₁ - l₂)
      (by rw [map_sub, h, sub_self]))
  have hfd0 : FiniteDimensional ℝ (ℕ →₀ ℝ) := FiniteDimensional.of_injective emb hinj
  let ft : Fintype ℕ := FiniteDimensional.fintypeBasisIndex
    (Finsupp.basisSingleOne : Module.Basis ℕ ℝ (ℕ →₀ ℝ))
  exact not_finite ℕ

private lemma continuous_eval_zero_bcf : Continuous (fun x : ℕ →ᵇ ℝ ↦ x 0) :=
  continuous_iff_continuousAt.mpr fun _ ↦ Metric.continuousAt_iff.mpr fun ε hε ↦
    ⟨ε, hε, fun _ hy ↦ (BoundedContinuousFunction.dist_coe_le_dist 0).trans_lt hy⟩

private noncomputable def peanoPerturbedField (_ : ℝ) (x : ℕ →ᵇ ℝ) : ℕ →ᵇ ℝ :=
  x + (2 * Real.sqrt |x 0| - x 0) • bcfBasisVec 0

private lemma continuous_uncurry_peanoPerturbedField :
    Continuous (Function.uncurry peanoPerturbedField) := by
  have heval : Continuous (fun p : ℝ × (ℕ →ᵇ ℝ) ↦ p.2 0) :=
    continuous_eval_zero_bcf.comp continuous_snd
  exact continuous_snd.add (((continuous_const.mul (Real.continuous_sqrt.comp heval.abs)).sub
    heval).smul continuous_const)

private lemma not_lipschitzOnWith_peanoPerturbedField :
    ¬ ∃ L : ℝ≥0, LipschitzOnWith L (peanoPerturbedField 0) (Metric.ball (0 : ℕ →ᵇ ℝ) 10) := by
  rintro ⟨L, hL⟩
  set M : ℝ := (L : ℝ) + 2
  have hM_pos : 0 < M := by positivity
  set δ : ℝ := 1 / M ^ 2
  have hδ_pos : 0 < δ := by positivity
  have hδ_le : δ ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num)
    (by nlinarith [L.coe_nonneg] : (4 : ℝ) ≤ M ^ 2)
  have hx_mem : δ • bcfBasisVec 0 ∈ Metric.ball (0 : ℕ →ᵇ ℝ) 10 := by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, norm_bcfBasisVec, mul_one,
      Real.norm_of_nonneg hδ_pos.le]; linarith
  have hdist := hL.dist_le_mul (δ • bcfBasisVec 0) hx_mem 0 (by simp)
  rw [dist_eq_norm, dist_eq_norm, sub_zero, show peanoPerturbedField 0 0 = 0 by
    simp [peanoPerturbedField], sub_zero, norm_smul, norm_bcfBasisVec, mul_one,
    Real.norm_of_nonneg hδ_pos.le] at hdist
  have hlow : 2 * Real.sqrt δ ≤ ‖peanoPerturbedField 0 (δ • bcfBasisVec 0)‖ := by
    have hle := (peanoPerturbedField 0 (δ • bcfBasisVec 0)).norm_coe_le_norm 0
    rwa [show (peanoPerturbedField 0 (δ • bcfBasisVec 0)) 0 = 2 * Real.sqrt δ by
      simp [peanoPerturbedField, abs_of_nonneg hδ_pos.le], Real.norm_of_nonneg (by positivity)]
      at hle
  have hsqrt_δ : Real.sqrt δ = 1 / M := by
    dsimp [δ]; rw [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq hM_pos.le]
  have hmul := mul_le_mul_of_nonneg_left (hsqrt_δ ▸ hlow.trans hdist) (sq_nonneg M)
  have hM_ne : M ≠ 0 := hM_pos.ne'
  rw [show M ^ 2 * (2 * (1 / M)) = 2 * M by field_simp,
    show M ^ 2 * ((L : ℝ) * (1 / M ^ 2)) = (L : ℝ) by field_simp] at hmul
  linarith [L.coe_nonneg]

/-- Intended-domain joint non-vacuity witness on the infinite-dimensional real Banach space
`ℕ →ᵇ ℝ`: on the proper open convex ball `U = Metric.ball 0 10` over `[0, 1]`, there exist jointly
continuous vector fields `f, g : ℝ → (ℕ →ᵇ ℝ) → (ℕ →ᵇ ℝ)` such that `f(0, ·)` is genuinely
non-Lipschitz on `U` with two distinct Peano solutions `y, y_same` sharing the same initial state
`y(0) = y_same(0)` (`y(1) ≠ y_same(1)`) as well as a third solution `y₁` with `y₁(0) ≠ y(0)`,
while `g` is `1`-Lipschitz on `U` with distinct solutions `z, z_same` in `U`, and `ϕ(t) = 18 + t`
is continuous and strictly positive on `[0, 1]`, simultaneously fulfilling every standing and local
hypothesis of the paper's theorems, remarks, and corollary together with their conclusions. -/
theorem exists_infiniteDimensional_banach_gronwall_witness :
    ¬ FiniteDimensional ℝ (ℕ →ᵇ ℝ) ∧ CompleteSpace (ℕ →ᵇ ℝ) ∧
      let U : Set (ℕ →ᵇ ℝ) := Metric.ball 0 10
      IsOpen U ∧ Convex ℝ U ∧ U ≠ univ ∧
      ∃ (f g : ℝ → (ℕ →ᵇ ℝ) → (ℕ →ᵇ ℝ)) (y y_same y₁ z : ℝ → (ℕ →ᵇ ℝ)) (ϕ : ℝ → ℝ),
        ContinuousOn (Function.uncurry f) (Icc 0 1 ×ˢ U) ∧
        ContinuousOn (Function.uncurry g) (Icc 0 1 ×ˢ U) ∧
        (¬ ∃ L : ℝ≥0, LipschitzOnWith L (f 0) U) ∧
        MapsTo y (Icc 0 1) U ∧ MapsTo y_same (Icc 0 1) U ∧
        MapsTo y₁ (Icc 0 1) U ∧ MapsTo z (Icc 0 1) U ∧
        (∀ t ∈ Icc 0 1, HasDerivWithinAt y (f t (y t)) (Icc 0 1) t) ∧
        (∀ t ∈ Icc 0 1, HasDerivWithinAt y_same (f t (y_same t)) (Icc 0 1) t) ∧
        (∀ t ∈ Icc 0 1, HasDerivWithinAt y₁ (f t (y₁ t)) (Icc 0 1) t) ∧
        (∀ t ∈ Icc 0 1, HasDerivWithinAt z (g t (z t)) (Icc 0 1) t) ∧
        (∀ t ∈ Icc 0 1, HasDerivWithinAt y_same (g t (y_same t)) (Icc 0 1) t) ∧
        y 0 = y_same 0 ∧ y 1 ≠ y_same 1 ∧ y 0 ≠ y₁ 0 ∧ z 0 ≠ y_same 0 ∧
        (∀ t ∈ Icc 0 1, ∀ x₁ ∈ U, ∀ x₂ ∈ U, ‖g t x₂ - g t x₁‖ ≤ 1 * ‖x₂ - x₁‖) ∧
        ContinuousOn ϕ (Icc 0 1) ∧ (∀ t ∈ Icc 0 1, 0 < ϕ t) ∧
        (∀ t ∈ Icc 0 1, ∀ x ∈ U, ‖f t x - g t x‖ ≤ ϕ t) ∧
        (∀ t ∈ Icc 0 1, ‖y t - z t‖ ≤ Real.exp (1 * |t - 0|) * ‖y 0 - z 0‖ +
          Real.exp (1 * |t - 0|) * ∫ s in (0 : ℝ)..t, Real.exp (-1 * |s - 0|) * ϕ s) ∧
        (∀ t ∈ Icc 0 1, ‖y t - y_same t‖ ≤
          Real.exp (1 * |t - 0|) * ∫ s in (0 : ℝ)..t, Real.exp (-1 * |s - 0|) * ϕ s) ∧
        (∀ t ∈ Icc 0 1, ‖y t - y₁ t‖ ≤ Real.exp (1 * |t - 0|) * ‖y 0 - y₁ 0‖ +
          2 * Real.exp (1 * |t - 0|) * ∫ s in (0 : ℝ)..t, Real.exp (-1 * |s - 0|) * ϕ s) ∧
        ∀ t ∈ Icc 0 1, ‖y_same t - z t‖ ≤ Real.exp (1 * |t - 0|) * ‖y_same 0 - z 0‖ := by
  refine ⟨not_finiteDimensional_bcf, inferInstance, ?_⟩; intro U
  have hU_ne_univ : U ≠ univ := fun hEq ↦ by
    have hmem : (10 : ℝ) • bcfBasisVec 0 ∈ U := hEq ▸ mem_univ _
    rw [Metric.mem_ball, dist_zero_right, norm_smul, norm_bcfBasisVec, mul_one] at hmem
    norm_num at hmem
  refine ⟨Metric.isOpen_ball, convex_ball 0 10, hU_ne_univ, ?_⟩
  let e₀ : ℕ →ᵇ ℝ := bcfBasisVec 0
  let e₁ : ℕ →ᵇ ℝ := bcfBasisVec 1
  let f : ℝ → (ℕ →ᵇ ℝ) → (ℕ →ᵇ ℝ) := peanoPerturbedField
  let g : ℝ → (ℕ →ᵇ ℝ) → (ℕ →ᵇ ℝ) := fun _ x ↦ x
  let y : ℝ → (ℕ →ᵇ ℝ) := fun t ↦ (t ^ 2) • e₀ + Real.exp t • e₁
  let y_same : ℝ → (ℕ →ᵇ ℝ) := fun t ↦ Real.exp t • e₁
  let y₁ : ℝ → (ℕ →ᵇ ℝ) := fun t ↦ (t ^ 2) • e₀
  let z : ℝ → (ℕ →ᵇ ℝ) := fun _ ↦ 0
  let ϕ : ℝ → ℝ := fun t ↦ 18 + t
  have hexp_le_3 : ∀ t ∈ Icc (0 : ℝ) 1, Real.exp t ≤ 3 := fun t ht ↦
    (Real.exp_le_exp.mpr ht.2).trans (Real.exp_one_lt_d9.le.trans (by norm_num))
  have hy_mem : MapsTo y (Icc 0 1) U := fun t ht ↦ by
    rw [Metric.mem_ball, dist_zero_right]
    have ht2 : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
    have hnorm : ‖(t ^ 2) • e₀ + Real.exp t • e₁‖ ≤ t ^ 2 + Real.exp t :=
      (norm_add_le _ _).trans (by
        rw [norm_smul, norm_smul, norm_bcfBasisVec, norm_bcfBasisVec, mul_one, mul_one,
          Real.norm_of_nonneg (sq_nonneg t), Real.norm_of_nonneg (Real.exp_pos t).le])
    linarith [hexp_le_3 t ht]
  have hy_same_mem : MapsTo y_same (Icc 0 1) U := fun t ht ↦ by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, norm_bcfBasisVec, mul_one,
      Real.norm_of_nonneg (Real.exp_pos t).le]; linarith [hexp_le_3 t ht]
  have hy₁_mem : MapsTo y₁ (Icc 0 1) U := fun t ht ↦ by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, norm_bcfBasisVec, mul_one,
      Real.norm_of_nonneg (sq_nonneg t)]; nlinarith [ht.1, ht.2]
  have hz_mem : MapsTo z (Icc 0 1) U := fun _ _ ↦ by simp [U, z]
  have hsq_deriv : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := fun t ↦ by
    simpa using hasDerivAt_pow 2 t
  have hy_deriv : ∀ t ∈ Icc 0 1, HasDerivWithinAt y (f t (y t)) (Icc 0 1) t := fun t ht ↦ by
    convert (((hsq_deriv t).smul_const e₀).add
      ((Real.hasDerivAt_exp t).smul_const e₁)).hasDerivWithinAt using 1
    have hy0 : y t 0 = t ^ 2 := by simp [y, e₀, e₁]
    ext n; simp only [f, peanoPerturbedField, hy0, abs_of_nonneg (sq_nonneg t), Real.sqrt_sq ht.1,
      y, e₀, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]; ring
  have hy_same_deriv_g : ∀ t ∈ Icc 0 1, HasDerivWithinAt y_same (g t (y_same t)) (Icc 0 1) t :=
    fun t _ ↦ ((Real.hasDerivAt_exp t).smul_const e₁).hasDerivWithinAt
  have hy_same_deriv_f : ∀ t ∈ Icc 0 1, HasDerivWithinAt y_same (f t (y_same t)) (Icc 0 1) t :=
    fun t ht ↦ by
      have hy0 : y_same t 0 = 0 := by simp [y_same, e₁]
      rw [show f t (y_same t) = g t (y_same t) by simp [f, g, peanoPerturbedField, hy0]]
      exact hy_same_deriv_g t ht
  have hy₁_deriv : ∀ t ∈ Icc 0 1, HasDerivWithinAt y₁ (f t (y₁ t)) (Icc 0 1) t := fun t ht ↦ by
    convert ((hsq_deriv t).smul_const e₀).hasDerivWithinAt using 1
    have hy0 : y₁ t 0 = t ^ 2 := by simp [y₁, e₀]
    ext n; simp only [f, peanoPerturbedField, hy0, abs_of_nonneg (sq_nonneg t), Real.sqrt_sq ht.1,
      y₁, e₀, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]; ring
  have hz_deriv : ∀ t ∈ Icc 0 1, HasDerivWithinAt z (g t (z t)) (Icc 0 1) t :=
    fun t _ ↦ hasDerivWithinAt_const t (Icc 0 1) 0
  have hy0_eq : y 0 = y_same 0 := by simp [y, y_same]
  have hy1_ne : y 1 ≠ y_same 1 := fun hEq ↦ by
    have h0 := congrArg (fun w : ℕ →ᵇ ℝ ↦ w 0) hEq; simp [y, y_same, e₀, e₁] at h0
  have hy0_ne_y₁ : y 0 ≠ y₁ 0 := fun hEq ↦ by
    have h1 := congrArg (fun w : ℕ →ᵇ ℝ ↦ w 1) hEq; simp [y, y₁, e₀, e₁] at h1
  have hz0_ne : z 0 ≠ y_same 0 := fun hEq ↦ by
    have h1 := congrArg (fun w : ℕ →ᵇ ℝ ↦ w 1) hEq; simp [z, y_same, e₁] at h1
  have hg_lip : ∀ t ∈ Icc 0 1, ∀ x₁ ∈ U, ∀ x₂ ∈ U, ‖g t x₂ - g t x₁‖ ≤ 1 * ‖x₂ - x₁‖ :=
    fun _ _ _ _ _ _ ↦ by simp [g]
  have hϕ_cont : ContinuousOn ϕ (Icc 0 1) := (continuous_const.add continuous_id).continuousOn
  have hϕ_pos : ∀ t ∈ Icc 0 1, 0 < ϕ t := fun t ht ↦ by dsimp [ϕ]; linarith [ht.1]
  have hfg_unif : ∀ t ∈ Icc 0 1, ∀ x ∈ U, ‖f t x - g t x‖ ≤ ϕ t := fun t ht x hx ↦ by
    rw [Metric.mem_ball, dist_zero_right] at hx
    have hx0 : |x 0| ≤ 10 := (x.norm_coe_le_norm 0).trans hx.le
    have hsqrt : Real.sqrt |x 0| ≤ 4 := by
      rw [show (4 : ℝ) = Real.sqrt (4 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (hx0.trans (by norm_num))
    rw [show f t x - g t x = (2 * Real.sqrt |x 0| - x 0) • e₀ by
      simp [f, g, peanoPerturbedField, e₀], norm_smul, norm_bcfBasisVec, mul_one, Real.norm_eq_abs]
    have habs : |2 * Real.sqrt |x 0| - x 0| ≤ 2 * Real.sqrt |x 0| + |x 0| :=
      (abs_sub _ _).trans (by rw [abs_of_nonneg (by positivity)])
    dsimp [ϕ]; linarith [ht.1]
  refine ⟨f, g, y, y_same, y₁, z, ϕ,
    continuous_uncurry_peanoPerturbedField.continuousOn, continuous_snd.continuousOn,
    not_lipschitzOnWith_peanoPerturbedField, hy_mem, hy_same_mem, hy₁_mem, hz_mem,
    hy_deriv, hy_same_deriv_f, hy₁_deriv, hz_deriv, hy_same_deriv_g,
    hy0_eq, hy1_ne, hy0_ne_y₁, hz0_ne, hg_lip, hϕ_cont, hϕ_pos, hfg_unif,
    gronwall_inequality_of_uniform_bound hy_mem hz_mem hy_deriv rfl hz_deriv rfl hg_lip hϕ_cont
      hfg_unif,
    gronwall_inequality_same_init hy_mem hy_same_mem hy_deriv hy0_eq hy_same_deriv_g rfl hg_lip
      hϕ_cont (fun t ht ↦ hfg_unif t ht (y t) (hy_mem ht)),
    gronwall_inequality_nearby_lipschitz hy_mem hy₁_mem hy_deriv rfl hy₁_deriv rfl hg_lip hϕ_cont
      hfg_unif,
    gronwall_inequality_same_ode hy_same_mem hz_mem hy_same_deriv_g rfl hz_deriv rfl hg_lip⟩

end Papers.arxiv_2503_23639
