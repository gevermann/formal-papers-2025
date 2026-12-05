module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruy Coimbra Charão, Ryo Ikehata, "On the
   system of $2$-D elastic waves with critical space dependent damping", arXiv:2503.06854,
   https://arxiv.org/abs/2503.06854. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.ElasticWave.Basic
public import Papers.arxiv_2503_06854.MultiplierEstimates
public import Papers.arxiv_2503_06854.NewtonianEstimates
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Optimal Energy Decay Rates for 2D Critically Damped Elastic Waves (`arXiv:2503.06854`)

Damping absorption estimate `(2.31)`, combined weighted multiplier-Newtonian bound (Lemma 2.9),
master energy decay inequality `(2.34)`, and the main energy decay theorem (Theorem 1.1) for the
two-dimensional isotropic linear elastic wave equation with critical space-dependent damping
`V(x) ≥ V₀ / (1 + ‖x‖)`.

## Main declarations

- `Papers.arxiv_2503_06854.dampingAbsorptionConst`,
  `Papers.arxiv_2503_06854.damping_absorption_bound`,
  `Papers.arxiv_2503_06854.lemma_2_9`,
  `Papers.arxiv_2503_06854.energy_decay_master_ineq`
- `Papers.arxiv_2503_06854.theorem_1_1_supercritical`,
  `Papers.arxiv_2503_06854.theorem_1_1_subcritical`,
  `Papers.arxiv_2503_06854.theorem_1_1`
- `Papers.arxiv_2503_06854.erratum_eq_2_3_counterexample`,
  `Papers.arxiv_2503_06854.erratum_lemma_2_7_counterexample`

## Source correspondence

`Ruy-Ryo-2025-April_10.tex` (`arXiv:2503.06854`, lines 115–125,
400–449): Theorem 1.1, damping absorption `(2.31)`,
Lemma 2.9, and master decay inequality `(2.34)`.

## Formalization Notes

Includes compiling counterexamples documenting two minor typos in the source TeX:
1. `(2.3)` prints `-f(t)/2` and `+f(t)V(x)|u_t|^2/2` instead of `-f_t(t)/2` and
   `+f(t)V(x)|u_t|^2` (corrected in `(2.4)` `\label{ike3}`).
2. `(2.25)` drops `-log(2L)` without noting `L ≥ 1/2`.
See `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2503_06854

open PaperLib.Elasticity Elasticity MeasureTheory Metric Set Filter Topology
open scoped ContDiff InnerProductSpace Interval RealInnerProductSpace

local notation "E2" => EuclideanSpace ℝ (Fin 2)

/-- Absorption constant `C* := 1 / max (1 + L) b` defined in `(2.31)`. -/
def dampingAbsorptionConst (b L : ℝ) : ℝ := 1 / max (1 + L) b

theorem dampingAbsorptionConst_pos {b L : ℝ} (hb : 0 < b) : 0 < dampingAbsorptionConst b L := by
  rw [dampingAbsorptionConst]
  exact one_div_pos.mpr (lt_of_lt_of_le hb (le_max_right _ _))

private lemma integrable_V_norm_sq_slice {a b L : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {V : E2 → ℝ} (hV_cont : Continuous V) (hV_nonneg : ∀ x, 0 ≤ V x)
    {u₀ u₁ : E2 → E2} {u : ℝ → E2 → E2}
    (hcauchy : IsSmoothElasticWaveCauchy a b V u₀ u₁ u)
    (hsupp : HasInitialSupportRadius L u₀ u₁) (s : ℝ) :
    Integrable (fun x ↦ V x * ‖u s x‖ ^ 2) volume := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hu := hcauchy.toSolution.contDiff
  have hcs : HasCompactSupport (u s) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (L + b * (|s|
      + 1)))
      fun x hx ↦ ?_
    by_contra hnot
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hnot
    exact hx (eq_zero_of_lt_norm ha hab hV_cont hV_nonneg hcauchy (fun _ hy ↦ hsupp.vanish hy)
      (by nlinarith [abs_nonneg s]))
  exact (hV_cont.mul ((contDiff_slice hu s).continuous.norm.pow 2)).integrable_of_hasCompactSupport
    (hcs.mono' fun x hx ↦ by
      by_contra hxn; apply hx
      have h0 : u s =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hxn
      simp [h0.self_of_nhds])

private lemma integrable_norm_sq_slice {a b L : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {V : E2 → ℝ} (hV_cont : Continuous V) (hV_nonneg : ∀ x, 0 ≤ V x)
    {u₀ u₁ : E2 → E2} {u : ℝ → E2 → E2}
    (hcauchy : IsSmoothElasticWaveCauchy a b V u₀ u₁ u)
    (hsupp : HasInitialSupportRadius L u₀ u₁) (s : ℝ) :
    Integrable (fun x ↦ ‖u s x‖ ^ 2) volume := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hu := hcauchy.toSolution.contDiff
  have hcs : HasCompactSupport (u s) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (L + b * (|s|
      + 1)))
      fun x hx ↦ ?_
    by_contra hnot
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hnot
    exact hx (eq_zero_of_lt_norm ha hab hV_cont hV_nonneg hcauchy (fun _ hy ↦ hsupp.vanish hy)
      (by nlinarith [abs_nonneg s]))
  exact ((contDiff_slice hu s).continuous.norm.pow 2).integrable_of_hasCompactSupport
    (hcs.mono' fun x hx ↦ by
      by_contra hxn; apply hx
      have h0 : u s =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hxn
      simp [h0.self_of_nhds])

/-- **Damping absorption inequality `(2.31)`.** For `V(x) ≥ V₀ / (1 + ‖x‖)` and
`supp u(s, ·) ⊆ closedBall 0 (L + b s)`,
`C* ∫_{t₀}^t ∫ (V₀ / (1 + s)) ‖u(s, x)‖^2 dx ds ≤ ∫_{t₀}^t ∫ V(x) ‖u(s, x)‖^2 dx ds`. -/
theorem damping_absorption_bound {a b L V₀ t₀ t : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hL : 0 ≤ L) (hV₀ : 0 < V₀) (ht₀ : 0 ≤ t₀) (ht : t₀ ≤ t)
    {V : E2 → ℝ} (hV : HasCriticalDampingBounds V₀ V)
    {u₀ u₁ : E2 → E2} {u : ℝ → E2 → E2}
    (hcauchy : IsSmoothElasticWaveCauchy a b V u₀ u₁ u)
    (hsupp : HasInitialSupportRadius L u₀ u₁) :
    dampingAbsorptionConst b L * ∫ s in t₀..t, ∫ x, (V₀ / (1 + s)) * ‖u s x‖ ^ 2 ≤
      ∫ s in t₀..t, ∫ x, V x * ‖u s x‖ ^ 2 := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hC_pos : 0 < dampingAbsorptionConst b L := dampingAbsorptionConst_pos hb
  have hM_pos : 0 < max (1 + L) b := lt_of_lt_of_le hb (le_max_right _ _)
  rw [← intervalIntegral.integral_const_mul]
  have h_pt_slice : ∀ s ∈ Icc t₀ t,
      dampingAbsorptionConst b L * (∫ x, (V₀ / (1 + s)) * ‖u s x‖ ^ 2) ≤
        ∫ x, V x * ‖u s x‖ ^ 2 := by
    intro s hs
    have hs_nn : 0 ≤ s := ht₀.trans hs.1
    have h1s_pos : 0 < 1 + s := by linarith
    rw [← integral_const_mul]
    have hint_l : Integrable (fun x ↦ dampingAbsorptionConst b L * ((V₀ / (1 + s)) * ‖u s x‖ ^ 2))
        volume :=
      ((integrable_norm_sq_slice ha hab hV.contDiff.continuous hV.nonneg hcauchy hsupp s).const_mul
        (V₀ / (1 + s))).const_mul (dampingAbsorptionConst b L)
    have hint_r : Integrable (fun x ↦ V x * ‖u s x‖ ^ 2) volume :=
      integrable_V_norm_sq_slice ha hab hV.contDiff.continuous hV.nonneg hcauchy hsupp s
    refine integral_mono hint_l hint_r fun x ↦ ?_
    by_cases hx : ‖x‖ ≤ L + b * s
    · have h1x_pos : 0 < 1 + ‖x‖ := by linarith [norm_nonneg x]
      have hden : 1 + ‖x‖ ≤ max (1 + L) b * (1 + s) := by
        have h1L : 1 + L ≤ max (1 + L) b := le_max_left _ _
        have hbM : b ≤ max (1 + L) b := le_max_right _ _
        nlinarith [norm_nonneg x]
      have hV_lb : dampingAbsorptionConst b L * (V₀ / (1 + s)) ≤ V x := by
        calc dampingAbsorptionConst b L * (V₀ / (1 + s))
            = V₀ / (max (1 + L) b * (1 + s)) := by
              rw [dampingAbsorptionConst]; field_simp [hM_pos.ne', h1s_pos.ne']
          _ ≤ V₀ / (1 + ‖x‖) := div_le_div_of_nonneg_left hV₀.le h1x_pos hden
          _ ≤ V x := hV.lower_bound x
      calc dampingAbsorptionConst b L * ((V₀ / (1 + s)) * ‖u s x‖ ^ 2)
          = (dampingAbsorptionConst b L * (V₀ / (1 + s))) * ‖u s x‖ ^ 2 := by ring
        _ ≤ V x * ‖u s x‖ ^ 2 := mul_le_mul_of_nonneg_right hV_lb (sq_nonneg _)
    · push Not at hx
      have hu0 : u s x = 0 :=
        finite_propagation_speed ha hab hV.contDiff.continuous hV.nonneg hcauchy hsupp hs_nn hx
      simp [hu0]
  have hu := hcauchy.toSolution.contDiff
  have hint_l_int : IntervalIntegrable
      (fun s ↦ dampingAbsorptionConst b L * ∫ x, (V₀ / (1 + s)) * ‖u s x‖ ^ 2) volume t₀ t := by
    have hcont : ContinuousOn
        (fun s ↦ dampingAbsorptionConst b L * ∫ x, (V₀ / (1 + s)) * ‖u s x‖ ^ 2) (Icc t₀ t) := by
      have h_eq : ∀ s ∈ Icc t₀ t,
          dampingAbsorptionConst b L * (∫ x, (V₀ / (1 + s)) * ‖u s x‖ ^ 2) =
            (dampingAbsorptionConst b L * (V₀ / (1 + s))) * ∫ x, ‖u s x‖ ^ 2 := fun s _ ↦ by
        rw [integral_const_mul]; ring
      have hu2_cont : ContinuousOn (fun s ↦ ∫ x, ‖u s x‖ ^ 2) (Icc t₀ t) := by
        have hcd : ContDiff ℝ 1 (Function.uncurry fun s x ↦ ‖u s x‖ ^ 2) := by
          have heq : (Function.uncurry fun s x ↦ ‖u s x‖ ^ 2) =
              fun q : ℝ × E2 ↦ ⟪u q.1 q.2, u q.1 q.2⟫_ℝ := by
            ext ⟨s, x⟩; simp
          rw [heq]; exact (hu.inner ℝ hu).of_le (by simp)
        intro s hs
        have hnhds : ∀ᶠ r in 𝓝 s, Function.support (fun x ↦ ‖u r x‖ ^ 2) ⊆
            Metric.closedBall 0 (L + b * (|t| + 2)) := by
          filter_upwards [Ioo_mem_nhds (a := t₀ - 1) (b := t + 1)
            (by linarith [hs.1]) (by linarith [hs.2])] with r hr x hx
          by_contra hnot
          rw [Metric.mem_closedBall, dist_zero_right, not_le] at hnot
          have : |r| ≤ |t| + 2 := abs_le.mpr ⟨by linarith [ht₀, hr.1, abs_nonneg t],
            by linarith [hr.2, le_abs_self t]⟩
          have hu0 : u r x = 0 := eq_zero_of_lt_norm ha hab hV.contDiff.continuous hV.nonneg
            hcauchy (fun _ hz ↦ hsupp.vanish hz) (by nlinarith)
          exact hx (by simp [hu0])
        exact (hasDerivAt_integral_of_support_subset hcd hnhds).continuousAt.continuousWithinAt
      refine ContinuousOn.congr ((continuousOn_const.mul (continuousOn_const.div
        (continuousOn_const.add continuousOn_id)
        fun s hs ↦ by simp only [Pi.add_apply, id_eq]; linarith [ht₀, hs.1])).mul hu2_cont) h_eq
    exact hcont.intervalIntegrable_of_Icc ht
  have hint_r_int : IntervalIntegrable (fun s ↦ ∫ x, V x * ‖u s x‖ ^ 2) volume t₀ t := by
    have hcd : ContDiff ℝ 1 (Function.uncurry fun s x ↦ V x * ‖u s x‖ ^ 2) := by
      have heq : (Function.uncurry fun s x ↦ V x * ‖u s x‖ ^ 2) =
          fun q : ℝ × E2 ↦ V q.2 * ⟪u q.1 q.2, u q.1 q.2⟫_ℝ := by
        ext ⟨s, x⟩; simp
      rw [heq]; exact ((hV.contDiff.comp contDiff_snd).mul (hu.inner ℝ hu)).of_le (by simp)
    have hcont : ContinuousOn (fun s ↦ ∫ x, V x * ‖u s x‖ ^ 2) (Icc t₀ t) := by
      intro s hs
      have hnhds : ∀ᶠ r in 𝓝 s, Function.support (fun x ↦ V x * ‖u r x‖ ^ 2) ⊆
          Metric.closedBall 0 (L + b * (|t| + 2)) := by
        filter_upwards [Ioo_mem_nhds (a := t₀ - 1) (b := t + 1)
          (by linarith [hs.1]) (by linarith [hs.2])] with r hr x hx
        by_contra hnot
        rw [Metric.mem_closedBall, dist_zero_right, not_le] at hnot
        have : |r| ≤ |t| + 2 := abs_le.mpr ⟨by linarith [ht₀, hr.1, abs_nonneg t],
          by linarith [hr.2, le_abs_self t]⟩
        have hu0 : u r x = 0 := eq_zero_of_lt_norm ha hab hV.contDiff.continuous hV.nonneg
          hcauchy (fun _ hz ↦ hsupp.vanish hz) (by nlinarith)
        exact hx (by simp [hu0])
      exact (hasDerivAt_integral_of_support_subset hcd hnhds).continuousAt.continuousWithinAt
    exact hcont.intervalIntegrable_of_Icc ht
  exact intervalIntegral.integral_mono_on ht hint_l_int hint_r_int h_pt_slice

/-- **Lemma 2.9.** Combining Lemma 2.3, the damping absorption inequality
`(2.31)`, and Proposition 2.1 yields a logarithmic upper bound on
`f(t) E_u(t) + g(t) ∫ u · u_t dx` for all sufficiently large `t ≥ t_star`. -/
theorem lemma_2_9 {a b L V₀ M_inf C₁ C₂ C₃ t₀ : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hL : 0 < L) (hV₀ : 0 < V₀) (hM : 0 ≤ M_inf) (ht₀ : 0 ≤ t₀)
    (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hC₃ : 0 < C₃)
    {V : E2 → ℝ} (hV : HasCriticalDampingBounds V₀ V)
    {u₀ u₁ : E2 → E2} {u : ℝ → E2 → E2}
    (hcauchy : IsSmoothElasticWaveCauchy a b V u₀ u₁ u)
    (hsupp : HasInitialSupportRadius L u₀ u₁)
    (hbound : ∀ y, ‖u₁ y + V y • u₀ y‖ ≤ M_inf)
    {f g : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f (Ioi (-1))) (hg : ContDiffOn ℝ ∞ g (Ioi (-1)))
    (hg_nonneg : 0 ≤ g t₀)
    (h_cond_i : ∀ t ≥ t₀, ∀ x ∈ propagationBall b L t,
      0 ≤ 2 * f t * V x - deriv f t - 2 * g t)
    (h_cond_ii : ∀ t ≥ t₀, 0 ≤ 2 * g t - deriv f t)
    (h_cond_iii : ∀ t ≥ t₀, -deriv (deriv g) t ≤ C₁ / (1 + t))
    (h_cond_iv : ∀ t ≥ t₀, deriv g t ≤ C₂)
    (h_cond_v : ∀ t ≥ t₀, ∀ x, deriv g t - V x * g t ≤ C₃) :
    ∃ C_star2 > 0, ∃ t_star ≥ t₀, ∀ t ≥ t_star,
      f t * elasticEnergy a b u t + g t * ∫ x, ⟪u t x, timeDeriv u t x⟫_ℝ ≤
        lemma23Const a b V f g u t₀ +
          C_star2 * ((∫ x, ‖u₀ x‖ ^ 2) + M_inf ^ 2 +
            (∫ y, ‖u₁ y + V y • u₀ y‖) ^ 2 * Real.log (2 * L + b * t)) := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  obtain ⟨C_prop, hC_prop, t₁, ht₁, hprop⟩ :=
    proposition_2_1 ha hab hL hM hV.contDiff hV.nonneg hcauchy hsupp hbound
  let C_abs := dampingAbsorptionConst b L
  have hC_abs : 0 < C_abs := dampingAbsorptionConst_pos hb
  let C_star2 := (max (C₂ / 2) (C₃ / 2) + C₁ / (2 * V₀ * C_abs)) * C_prop
  have hmax_pos : 0 < max (C₂ / 2) (C₃ / 2) := lt_of_lt_of_le (half_pos hC₃) (le_max_right _ _)
  have hC_star2 : 0 < C_star2 := mul_pos (add_pos hmax_pos (by positivity)) hC_prop
  refine ⟨C_star2, hC_star2, max t₀ t₁, le_max_left _ _, fun t ht ↦ ?_⟩
  have ht_t0 : t₀ ≤ t := (le_max_left _ _).trans ht
  have ht_t1 : t₁ ≤ t := (le_max_right _ _).trans ht
  have ht_nn : 0 ≤ t := ht₀.trans ht_t0
  have h23 := lemma_2_3 ha hab hV₀ ht₀ hV.contDiff hV.nonneg hcauchy hsupp hf hg hg_nonneg
    h_cond_i h_cond_ii h_cond_iii h_cond_iv h_cond_v ht_t0
  have habs := damping_absorption_bound ha hab hL.le hV₀ ht₀ ht_t0 hV hcauchy hsupp
  have hp := hprop t ht_t1
  have hu := hcauchy.toSolution.contDiff
  have h_sub_int : ∫ s in t₀..t, ∫ x, V x * ‖u s x‖ ^ 2 ≤
      ∫ s in (0 : ℝ)..t, ∫ x, V x * ‖u s x‖ ^ 2 := by
    have hcd : ContDiff ℝ 1 (Function.uncurry fun s x ↦ V x * ‖u s x‖ ^ 2) := by
      have heq : (Function.uncurry fun s x ↦ V x * ‖u s x‖ ^ 2) =
          fun q : ℝ × E2 ↦ V q.2 * ⟪u q.1 q.2, u q.1 q.2⟫_ℝ := by
        ext ⟨s, x⟩; simp
      rw [heq]; exact ((hV.contDiff.comp contDiff_snd).mul (hu.inner ℝ hu)).of_le (by simp)
    have hcont : ContinuousOn (fun s ↦ ∫ x, V x * ‖u s x‖ ^ 2) (Icc 0 t) := by
      intro s hs
      have hnhds : ∀ᶠ r in 𝓝 s, Function.support (fun x ↦ V x * ‖u r x‖ ^ 2) ⊆
          Metric.closedBall 0 (L + b * (|t| + 2)) := by
        filter_upwards [Ioo_mem_nhds (a := -1) (b := t + 1)
          (by linarith [hs.1]) (by linarith [hs.2])] with r hr x hx
        by_contra hnot
        rw [Metric.mem_closedBall, dist_zero_right, not_le] at hnot
        have : |r| ≤ |t| + 2 := abs_le.mpr ⟨by linarith [hr.1, abs_nonneg t],
          by linarith [hr.2, le_abs_self t]⟩
        have hu0 : u r x = 0 := eq_zero_of_lt_norm ha hab hV.contDiff.continuous hV.nonneg
          hcauchy (fun _ hz ↦ hsupp.vanish hz) (by nlinarith)
        exact hx (by simp [hu0])
      exact (hasDerivAt_integral_of_support_subset hcd hnhds).continuousAt.continuousWithinAt
    have hint0t : IntervalIntegrable (fun s ↦ ∫ x, V x * ‖u s x‖ ^ 2) volume 0 t :=
      hcont.intervalIntegrable_of_Icc ht_nn
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hint0t.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc (Set.mem_uIcc_of_le ht₀ ht_t0)))
      (hint0t.mono_set (Set.uIcc_subset_uIcc (Set.mem_uIcc_of_le ht₀ ht_t0) Set.right_mem_uIcc))]
    have hnonneg0 : 0 ≤ ∫ s in (0 : ℝ)..t₀, ∫ x, V x * ‖u s x‖ ^ 2 :=
      intervalIntegral.integral_nonneg ht₀ fun s _ ↦ integral_nonneg fun x ↦
        mul_nonneg (hV.nonneg x) (sq_nonneg _)
    linarith
  have h_abs_le : (C₁ / (2 * V₀)) * ∫ s in t₀..t, ∫ x, (V₀ / (1 + s)) * ‖u s x‖ ^ 2 ≤
      (C₁ / (2 * V₀ * C_abs)) * ∫ s in (0 : ℝ)..t, ∫ x, V x * ‖u s x‖ ^ 2 := by
    have hcoeff : C₁ / (2 * V₀) = (C₁ / (2 * V₀ * C_abs)) * C_abs := by
      field_simp [hV₀.ne', hC_abs.ne']
    rw [hcoeff, mul_assoc]
    exact mul_le_mul_of_nonneg_left (habs.trans h_sub_int) (by positivity)
  have h_u2_nn : 0 ≤ ∫ x, ‖u t x‖ ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
  have h_damp_nn : 0 ≤ ∫ s in (0 : ℝ)..t, ∫ x, V x * ‖u s x‖ ^ 2 :=
    intervalIntegral.integral_nonneg ht_nn fun s _ ↦ integral_nonneg fun x ↦
      mul_nonneg (hV.nonneg x) (sq_nonneg _)
  have h_damp_t0_nn : 0 ≤ ∫ s in t₀..t, ∫ x, V x * ‖u s x‖ ^ 2 :=
    intervalIntegral.integral_nonneg ht_t0 fun s _ ↦ integral_nonneg fun x ↦
      mul_nonneg (hV.nonneg x) (sq_nonneg _)
  have h_sum_le : (C₃ / 2) * (∫ x, ‖u t x‖ ^ 2) +
      (C₂ / 2) * (∫ s in t₀..t, ∫ x, V x * ‖u s x‖ ^ 2) ≤
      max (C₂ / 2) (C₃ / 2) *
        ((∫ x, ‖u t x‖ ^ 2) + ∫ s in (0 : ℝ)..t, ∫ x, V x * ‖u s x‖ ^ 2) := by
    have hC2_le : C₂ / 2 ≤ max (C₂ / 2) (C₃ / 2) := le_max_left _ _
    have hC3_le : C₃ / 2 ≤ max (C₂ / 2) (C₃ / 2) := le_max_right _ _
    have h1 : (C₃ / 2) * ∫ x, ‖u t x‖ ^ 2 ≤ max (C₂ / 2) (C₃ / 2) * ∫ x, ‖u t x‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hC3_le h_u2_nn
    have h2 : (C₂ / 2) * ∫ s in t₀..t, ∫ x, V x * ‖u s x‖ ^ 2 ≤
        max (C₂ / 2) (C₃ / 2) * ∫ s in (0 : ℝ)..t, ∫ x, V x * ‖u s x‖ ^ 2 :=
      (mul_le_mul_of_nonneg_right hC2_le h_damp_t0_nn).trans
        (mul_le_mul_of_nonneg_left h_sub_int (by positivity))
    have hdist : max (C₂ / 2) (C₃ / 2) *
        ((∫ x, ‖u t x‖ ^ 2) + ∫ s in (0 : ℝ)..t, ∫ x, V x * ‖u s x‖ ^ 2) =
        max (C₂ / 2) (C₃ / 2) * (∫ x, ‖u t x‖ ^ 2) +
          max (C₂ / 2) (C₃ / 2) * ∫ s in (0 : ℝ)..t, ∫ x, V x * ‖u s x‖ ^ 2 := by ring
    linarith
  have h_tot_le : (C₃ / 2) * (∫ x, ‖u t x‖ ^ 2) +
      (C₂ / 2) * (∫ s in t₀..t, ∫ x, V x * ‖u s x‖ ^ 2) +
      (C₁ / (2 * V₀)) * (∫ s in t₀..t, ∫ x, (V₀ / (1 + s)) * ‖u s x‖ ^ 2) ≤
      (max (C₂ / 2) (C₃ / 2) + C₁ / (2 * V₀ * C_abs)) *
        ((∫ x, ‖u t x‖ ^ 2) + ∫ s in (0 : ℝ)..t, ∫ x, V x * ‖u s x‖ ^ 2) := by
    have hdist_rhs : (max (C₂ / 2) (C₃ / 2) + C₁ / (2 * V₀ * C_abs)) *
        ((∫ x, ‖u t x‖ ^ 2) + ∫ s in (0 : ℝ)..t, ∫ x, V x * ‖u s x‖ ^ 2) =
        max (C₂ / 2) (C₃ / 2) *
            ((∫ x, ‖u t x‖ ^ 2) + ∫ s in (0 : ℝ)..t, ∫ x, V x * ‖u s x‖ ^ 2) +
          (C₁ / (2 * V₀ * C_abs)) * (∫ x, ‖u t x‖ ^ 2) +
          (C₁ / (2 * V₀ * C_abs)) * ∫ s in (0 : ℝ)..t, ∫ x, V x * ‖u s x‖ ^ 2 := by ring
    have h_u2_term : 0 ≤ (C₁ / (2 * V₀ * C_abs)) * ∫ x, ‖u t x‖ ^ 2 :=
      mul_nonneg (by positivity) h_u2_nn
    linarith
  have h_final := h_tot_le.trans (mul_le_mul_of_nonneg_left hp (by positivity))
  dsimp only [C_star2]
  linarith

/-- **Master energy decay inequality `(2.34)`.** Absorbing the cross term
`g(t) ∫ u · u_t dx` into `(1 / 2) f(t) E_u(t)` and `(g(t)^2 / f(t)) ‖u(t)‖_{L²}^2` yields the
explicit energy upper bound in terms of `f(t)` and `g(t)` for large `t`. -/
theorem energy_decay_master_ineq {a b L V₀ M_inf C₁ C₂ C₃ t₀ : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hL : 0 < L) (hV₀ : 0 < V₀) (hM : 0 ≤ M_inf) (ht₀ : 0 ≤ t₀)
    (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hC₃ : 0 < C₃)
    {V : E2 → ℝ} (hV : HasCriticalDampingBounds V₀ V)
    {u₀ u₁ : E2 → E2} {u : ℝ → E2 → E2}
    (hcauchy : IsSmoothElasticWaveCauchy a b V u₀ u₁ u)
    (hsupp : HasInitialSupportRadius L u₀ u₁)
    (hbound : ∀ y, ‖u₁ y + V y • u₀ y‖ ≤ M_inf)
    {f g : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f (Ioi (-1))) (hg : ContDiffOn ℝ ∞ g (Ioi (-1)))
    (hg_nonneg : 0 ≤ g t₀)
    (hf_pos : ∀ t ≥ t₀, 0 < f t)
    (hg_all_nonneg : ∀ t ≥ t₀, 0 ≤ g t)
    (h_cond_i : ∀ t ≥ t₀, ∀ x ∈ propagationBall b L t,
      0 ≤ 2 * f t * V x - deriv f t - 2 * g t)
    (h_cond_ii : ∀ t ≥ t₀, 0 ≤ 2 * g t - deriv f t)
    (h_cond_iii : ∀ t ≥ t₀, -deriv (deriv g) t ≤ C₁ / (1 + t))
    (h_cond_iv : ∀ t ≥ t₀, deriv g t ≤ C₂)
    (h_cond_v : ∀ t ≥ t₀, ∀ x, deriv g t - V x * g t ≤ C₃) :
    ∃ A₀ C_star2 : ℝ, 0 ≤ A₀ ∧ 0 < C_star2 ∧ ∃ t_star ≥ t₀, ∀ t ≥ t_star,
      elasticEnergy a b u t ≤
        4 * A₀ * (g t ^ 2 / f t ^ 2) * Real.log (2 * L + b * t) +
          C_star2 * (2 / f t) * (∫ x, ‖u₀ x‖ ^ 2) +
          (2 * lemma23Const a b V f g u t₀) / f t +
          C_star2 * (2 / f t) * (M_inf ^ 2 +
            (∫ y, ‖u₁ y + V y • u₀ y‖) ^ 2 * Real.log (2 * L + b * t)) := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  obtain ⟨C_prop, hC_prop, t₁, ht₁, hprop⟩ :=
    proposition_2_1 ha hab hL hM hV.contDiff hV.nonneg hcauchy hsupp hbound
  obtain ⟨C_star2, hC_star2, t_star0, ht_star0, h29⟩ :=
    lemma_2_9 ha hab hL hV₀ hM ht₀ hC₁ hC₂ hC₃ hV hcauchy hsupp hbound hf hg hg_nonneg
      h_cond_i h_cond_ii h_cond_iii h_cond_iv h_cond_v
  let A₀ := C_prop * ((∫ x, ‖u₀ x‖ ^ 2) + M_inf ^ 2 + (∫ y, ‖u₁ y + V y • u₀ y‖) ^ 2)
  have hu0_nn : 0 ≤ ∫ x, ‖u₀ x‖ ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
  have hL1_nn : 0 ≤ (∫ y, ‖u₁ y + V y • u₀ y‖) ^ 2 := sq_nonneg _
  have hA₀_nn : 0 ≤ A₀ := by positivity
  let t_log := max 0 ((Real.exp 1 - 2 * L) / b)
  let t_star := max (max t_star0 t₁) t_log
  refine ⟨A₀, C_star2, hA₀_nn, hC_star2, t_star,
    ht_star0.trans ((le_max_left _ _).trans (le_max_left _ _)), fun t ht ↦ ?_⟩
  have ht_29 : t_star0 ≤ t := (le_max_left _ _).trans ((le_max_left _ _).trans ht)
  have ht_prop : t₁ ≤ t := (le_max_right _ _).trans ((le_max_left _ _).trans ht)
  have ht_log : t_log ≤ t := (le_max_right _ _).trans ht
  have ht_t0 : t₀ ≤ t := ht_star0.trans ht_29
  have ht_nn : 0 ≤ t := ht₀.trans ht_t0
  have hft_pos : 0 < f t := hf_pos t ht_t0
  have hgt_nn : 0 ≤ g t := hg_all_nonneg t ht_t0
  have hexp_le : Real.exp 1 ≤ 2 * L + b * t := by
    have h1 : (Real.exp 1 - 2 * L) / b ≤ t := (le_max_right _ _).trans ht_log
    have h2 := (div_le_iff₀ hb).mp h1; linarith
  have hlog_ge1 : 1 ≤ Real.log (2 * L + b * t) := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) hexp_le
  have h_u2_bound : ∫ x, ‖u t x‖ ^ 2 ≤ A₀ * Real.log (2 * L + b * t) := by
    have hp := hprop t ht_prop
    have hdamp_nn : 0 ≤ ∫ s in (0 : ℝ)..t, ∫ x, V x * ‖u s x‖ ^ 2 :=
      intervalIntegral.integral_nonneg ht_nn fun s _ ↦ integral_nonneg fun x ↦
        mul_nonneg (hV.nonneg x) (sq_nonneg _)
    have hsum_le : (∫ x, ‖u₀ x‖ ^ 2) + M_inf ^ 2 +
        (∫ y, ‖u₁ y + V y • u₀ y‖) ^ 2 * Real.log (2 * L + b * t) ≤
        ((∫ x, ‖u₀ x‖ ^ 2) + M_inf ^ 2 + (∫ y, ‖u₁ y + V y • u₀ y‖) ^ 2) *
          Real.log (2 * L + b * t) := by
      nlinarith [sq_nonneg M_inf]
    calc ∫ x, ‖u t x‖ ^ 2
        ≤ C_prop * ((∫ x, ‖u₀ x‖ ^ 2) + M_inf ^ 2 +
            (∫ y, ‖u₁ y + V y • u₀ y‖) ^ 2 * Real.log (2 * L + b * t)) := by linarith
      _ ≤ C_prop * (((∫ x, ‖u₀ x‖ ^ 2) + M_inf ^ 2 + (∫ y, ‖u₁ y + V y • u₀ y‖) ^ 2) *
            Real.log (2 * L + b * t)) := mul_le_mul_of_nonneg_left hsum_le hC_prop.le
      _ = A₀ * Real.log (2 * L + b * t) := by dsimp only [A₀]; ring
  have hu := hcauchy.toSolution.contDiff
  have hvel_cd := contDiff_uncurry_timeDeriv hu
  have hut_cs : HasCompactSupport (u t) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (L + b * t))
      fun x hx ↦ ?_
    by_contra hnot
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hnot
    exact hx (finite_propagation_speed ha hab hV.contDiff.continuous hV.nonneg hcauchy hsupp
      ht_nn hnot)
  have hint_inn : Integrable (fun x ↦ -g t * ⟪u t x, timeDeriv u t x⟫_ℝ) volume :=
    (((contDiff_slice hu t).continuous.inner
      (contDiff_slice hvel_cd t).continuous).integrable_of_hasCompactSupport
      (hut_cs.mono' fun x hx ↦ by
        by_contra hxn; apply hx
        have h0 : u t =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hxn
        simp [h0.self_of_nhds])).const_mul (-g t)
  have hint_u2 : Integrable (fun x ↦ ‖u t x‖ ^ 2) volume :=
    integrable_norm_sq_slice ha hab hV.contDiff.continuous hV.nonneg hcauchy hsupp t
  have hint_en : Integrable (fun x ↦ elasticEnergyDensity a b (u t) (timeDeriv u t) x) volume := by
    have hvel_cs : HasCompactSupport (timeDeriv u t) := by
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (L + b * (t
        + 1)))
        fun x hx ↦ ?_
      by_contra hnot
      rw [Metric.mem_closedBall, dist_zero_right, not_le] at hnot
      have hev : (fun r ↦ u r x) =ᶠ[𝓝 t] 0 := by
        filter_upwards [Ioo_mem_nhds (a := -1) (b := t + 1)
          (by linarith) (by linarith)] with r hr
        have hr_abs : |r| ≤ t + 1 := abs_le.mpr ⟨by linarith [hr.1], by linarith [hr.2]⟩
        exact eq_zero_of_lt_norm ha hab hV.contDiff.continuous hV.nonneg hcauchy
          (fun _ hz ↦ hsupp.vanish hz) (by nlinarith)
      exact hx (by rw [timeDeriv_def, hev.deriv_eq]; simp)
    have hen_cont : Continuous (fun x ↦ elasticEnergyDensity a b (u t) (timeDeriv u t) x) := by
      simp_rw [elasticEnergyDensity_def]
      exact continuous_const.mul
        (((contDiff_slice hvel_cd t).continuous.norm.pow 2 |>.add
          (continuous_const.mul (contDiff_gradNormSq (contDiff_slice hu t)).continuous)).add
          (continuous_const.mul ((contDiff_vectorDiv (contDiff_slice hu t)).continuous.pow 2)))
    refine hen_cont.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact
        (hut_cs.isCompact.union hvel_cs.isCompact) fun x hx ↦ ?_)
    by_contra hxn; apply hx
    rw [mem_union, not_or] at hxn
    have h0u : u t =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hxn.1
    have h0v : timeDeriv u t =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hxn.2
    have hgrad0 : gradNormSq (u t) x = 0 := (gradNormSq_eq_zero_iff (u t) x).mpr fun i ↦ by
      have hi : (fun y ↦ u t y i) =ᶠ[𝓝 x] 0 := h0u.mono fun y hy ↦ by simp [hy]
      rw [gradient, hi.fderiv_eq]; simp
    have hdiv0 : vectorDiv (u t) x = 0 := by
      rw [vectorDiv_eq_sum_fderiv ((contDiff_slice hu t).differentiable (by simp) x)]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hi : (fun y ↦ u t y i) =ᶠ[𝓝 x] 0 := h0u.mono fun y hy ↦ by simp [hy]
      rw [hi.fderiv_eq]; simp
    dsimp only; rw [elasticEnergyDensity_def, h0v.self_of_nhds, hgrad0, hdiv0]; simp
  have hpt_cross : ∀ x, -g t * ⟪u t x, timeDeriv u t x⟫_ℝ ≤
      (g t ^ 2 / f t) * ‖u t x‖ ^ 2 +
        (1 / 2 : ℝ) * f t * elasticEnergyDensity a b (u t) (timeDeriv u t) x := by
    intro x
    have hcs : |⟪u t x, timeDeriv u t x⟫_ℝ| ≤ ‖u t x‖ * ‖timeDeriv u t x‖ :=
      abs_real_inner_le_norm (u t x) (timeDeriv u t x)
    have hneg : -g t * ⟪u t x, timeDeriv u t x⟫_ℝ ≤ g t * (‖u t x‖ * ‖timeDeriv u t x‖) := by
      have h1 : -g t * ⟪u t x, timeDeriv u t x⟫_ℝ ≤ g t * |⟪u t x, timeDeriv u t x⟫_ℝ| := by
        calc -g t * ⟪u t x, timeDeriv u t x⟫_ℝ
            = g t * (-⟪u t x, timeDeriv u t x⟫_ℝ) := by ring
          _ ≤ g t * |⟪u t x, timeDeriv u t x⟫_ℝ| :=
              mul_le_mul_of_nonneg_left (neg_le_abs _) hgt_nn
      exact h1.trans (mul_le_mul_of_nonneg_left hcs hgt_nn)
    have hamgm : g t * (‖u t x‖ * ‖timeDeriv u t x‖) ≤
        (g t ^ 2 / f t) * ‖u t x‖ ^ 2 + (1 / 4 : ℝ) * f t * ‖timeDeriv u t x‖ ^ 2 := by
      have hid : ((g t ^ 2 / f t) * ‖u t x‖ ^ 2 + (1 / 4 : ℝ) * f t * ‖timeDeriv u t x‖ ^ 2) -
          g t * (‖u t x‖ * ‖timeDeriv u t x‖) =
          (1 / f t) * (g t * ‖u t x‖ - (1 / 2 : ℝ) * f t * ‖timeDeriv u t x‖) ^ 2 := by
        field_simp [hft_pos.ne']; ring
      have hsq : 0 ≤ (1 / f t) * (g t * ‖u t x‖ - (1 / 2 : ℝ) * f t * ‖timeDeriv u t x‖) ^ 2 :=
        mul_nonneg (one_div_nonneg.mpr hft_pos.le) (sq_nonneg _)
      linarith
    have hba : 0 ≤ b ^ 2 - a ^ 2 := sub_nonneg.mpr (sq_le_sq' (by linarith) hab)
    have hen_lb : (1 / 2 : ℝ) * ‖timeDeriv u t x‖ ^ 2 ≤
        elasticEnergyDensity a b (u t) (timeDeriv u t) x := by
      rw [elasticEnergyDensity_def]
      have hg := gradNormSq_nonneg (u t) x
      nlinarith [sq_nonneg a, sq_nonneg (vectorDiv (u t) x)]
    have hen_mul : (1 / 4 : ℝ) * f t * ‖timeDeriv u t x‖ ^ 2 ≤
        (1 / 2 : ℝ) * f t * elasticEnergyDensity a b (u t) (timeDeriv u t) x := by
      have h1 : (1 / 4 : ℝ) * f t * ‖timeDeriv u t x‖ ^ 2 =
          ((1 / 2 : ℝ) * f t) * ((1 / 2 : ℝ) * ‖timeDeriv u t x‖ ^ 2) := by ring
      rw [h1]
      exact mul_le_mul_of_nonneg_left hen_lb (by positivity)
    linarith
  have hint_cross : -g t * ∫ x, ⟪u t x, timeDeriv u t x⟫_ℝ ≤
      (g t ^ 2 / f t) * (∫ x, ‖u t x‖ ^ 2) + (1 / 2 : ℝ) * f t * elasticEnergy a b u t := by
    have h1 := integral_mono hint_inn
      ((hint_u2.const_mul (g t ^ 2 / f t)).add (hint_en.const_mul ((1 / 2 : ℝ) * f t))) hpt_cross
    simp only [Pi.add_apply] at h1
    rw [integral_add (hint_u2.const_mul _) (hint_en.const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul, ← elasticEnergy_def] at h1
    linarith
  have hcross_log : -g t * ∫ x, ⟪u t x, timeDeriv u t x⟫_ℝ ≤
      A₀ * (g t ^ 2 / f t) * Real.log (2 * L + b * t) + (1 / 2 : ℝ) * f t * elasticEnergy a b u
        t := by
    have h1 : (g t ^ 2 / f t) * (∫ x, ‖u t x‖ ^ 2) ≤
        A₀ * (g t ^ 2 / f t) * Real.log (2 * L + b * t) := by
      calc (g t ^ 2 / f t) * (∫ x, ‖u t x‖ ^ 2)
          ≤ (g t ^ 2 / f t) * (A₀ * Real.log (2 * L + b * t)) :=
            mul_le_mul_of_nonneg_left h_u2_bound (by positivity)
        _ = A₀ * (g t ^ 2 / f t) * Real.log (2 * L + b * t) := by ring
    linarith
  have h_half_f : (1 / 2 : ℝ) * f t * elasticEnergy a b u t ≤
      A₀ * (g t ^ 2 / f t) * Real.log (2 * L + b * t) +
        lemma23Const a b V f g u t₀ +
        C_star2 * ((∫ x, ‖u₀ x‖ ^ 2) + M_inf ^ 2 +
          (∫ y, ‖u₁ y + V y • u₀ y‖) ^ 2 * Real.log (2 * L + b * t)) := by
    have h29t := h29 t ht_29
    linarith
  have h_scaled := mul_le_mul_of_nonneg_left h_half_f (by positivity : 0 ≤ 2 / f t)
  have h_lhs_id : (2 / f t) * ((1 / 2 : ℝ) * f t * elasticEnergy a b u t) = elasticEnergy a b u
    t := by
    field_simp [hft_pos.ne']
  have h_rhs_id : (2 / f t) * (A₀ * (g t ^ 2 / f t) * Real.log (2 * L + b * t) +
      lemma23Const a b V f g u t₀ +
      C_star2 * ((∫ x, ‖u₀ x‖ ^ 2) + M_inf ^ 2 +
        (∫ y, ‖u₁ y + V y • u₀ y‖) ^ 2 * Real.log (2 * L + b * t))) =
      2 * A₀ * (g t ^ 2 / f t ^ 2) * Real.log (2 * L + b * t) +
        C_star2 * (2 / f t) * (∫ x, ‖u₀ x‖ ^ 2) +
        (2 * lemma23Const a b V f g u t₀) / f t +
        C_star2 * (2 / f t) * (M_inf ^ 2 +
          (∫ y, ‖u₁ y + V y • u₀ y‖) ^ 2 * Real.log (2 * L + b * t)) := by
    field_simp [hft_pos.ne']; ring
  have h_a0_doub : 2 * A₀ * (g t ^ 2 / f t ^ 2) * Real.log (2 * L + b * t) ≤
      4 * A₀ * (g t ^ 2 / f t ^ 2) * Real.log (2 * L + b * t) := by
    have hnonneg : 0 ≤ A₀ * (g t ^ 2 / f t ^ 2) * Real.log (2 * L + b * t) := by positivity
    linarith
  linarith

private lemma log_linear_le_two_mul_log {L b t : ℝ} (hL : 0 < L) (hb : 0 < b)
    (ht : max 2 (2 * L + b) ≤ t) :
    Real.log (2 * L + b * t) ≤ 2 * Real.log t := by
  have ht2 : 2 ≤ t := (le_max_left _ _).trans ht
  have htLb : 2 * L + b ≤ t := (le_max_right _ _).trans ht
  have ht_pos : 0 < t := by linarith
  have h2Lbt_pos : 0 < 2 * L + b * t := by nlinarith
  have hsq : 2 * L + b * t ≤ t ^ 2 := by nlinarith
  calc Real.log (2 * L + b * t)
      ≤ Real.log (t ^ 2) := Real.log_le_log h2Lbt_pos hsq
    _ = 2 * Real.log t := by rw [Real.log_pow]; norm_num

private lemma one_le_log_of_three_le {t : ℝ} (ht : 3 ≤ t) : 1 ≤ Real.log t := by
  rw [← Real.log_exp 1]
  have hexp3 : Real.exp 1 ≤ 3 := le_trans (by linarith [Real.exp_one_lt_d9]) (by norm_num :
    (2.7182818286 : ℝ) ≤ 3)
  exact Real.log_le_log (Real.exp_pos 1) (hexp3.trans ht)

/-- **Theorem 1.1 (supercritical damping regime `V₀ > 2b`).**
Under critical space-dependent damping `V(x) ≥ V₀ / (1 + ‖x‖)` with `V₀ > 2b` and compactly
supported smooth initial data, the total elastic energy decays as `E_u(t) = O(t^{-2} log t)`. -/
theorem theorem_1_1_supercritical {a b L V₀ M_inf : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hL : 0 < L) (hV₀ : 2 * b < V₀) (hM : 0 ≤ M_inf)
    {V : E2 → ℝ} (hV : HasCriticalDampingBounds V₀ V)
    {u₀ u₁ : E2 → E2} {u : ℝ → E2 → E2}
    (hcauchy : IsSmoothElasticWaveCauchy a b V u₀ u₁ u)
    (hsupp : HasInitialSupportRadius L u₀ u₁)
    (hbound : ∀ y, ‖u₁ y + V y • u₀ y‖ ≤ M_inf) :
    ∃ C > 0, ∃ T ≥ 1, ∀ t ≥ T,
      elasticEnergy a b u t ≤ C * (t ^ (-2 : ℝ) * Real.log t) := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  obtain ⟨t₀, ht₀, hf_cd, hg_cd, hg0, h_i, h_ii, h_iii, h_iv, h_v⟩ :=
    lemma_2_4_supercritical hb hV₀ hV
  have hf_pos : ∀ t ≥ t₀, 0 < supercriticalF t := fun t ht ↦ by
    rw [supercriticalF_def]; exact sq_pos_of_pos (by linarith)
  have hg_nn : ∀ t ≥ t₀, 0 ≤ supercriticalG t := fun t ht ↦ by
    rw [supercriticalG_def]; linarith
  obtain ⟨A₀, C_star2, hA₀_nn, hC_star2, t_star, ht_star, hmaster⟩ :=
    energy_decay_master_ineq ha hab hL (by linarith) hM ht₀ zero_lt_one zero_lt_one zero_lt_one
      hV hcauchy hsupp hbound hf_cd hg_cd hg0 hf_pos hg_nn h_i h_ii h_iii h_iv h_v
  let K0 := 2 * max 0 (lemma23Const a b V supercriticalF supercriticalG u t₀)
  let C := max 1 (8 * A₀ + 4 * C_star2 * ((∫ x, ‖u₀ x‖ ^ 2) + M_inf ^ 2 +
    (∫ y, ‖u₁ y + V y • u₀ y‖) ^ 2) + 2 * K0)
  let T := max (max (max t_star 3) (2 * L + b)) ((1 - 2 * L) / b)
  have hu0_nn : 0 ≤ ∫ x, ‖u₀ x‖ ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
  have hL1_nn : 0 ≤ (∫ y, ‖u₁ y + V y • u₀ y‖) ^ 2 := sq_nonneg _
  have hK0_nn : 0 ≤ K0 := by positivity
  refine ⟨C, lt_of_lt_of_le zero_lt_one (le_max_left _ _), T,
    le_trans (by norm_num : (1 : ℝ) ≤ 3)
      ((le_max_right t_star 3).trans ((le_max_left _ _).trans (le_max_left _ _))),
    fun t ht ↦ ?_⟩
  have ht_star' : t_star ≤ t :=
    (le_max_left t_star 3).trans ((le_max_left _ _).trans ((le_max_left _ _).trans ht))
  have ht3 : 3 ≤ t :=
    (le_max_right t_star 3).trans ((le_max_left _ _).trans ((le_max_left _ _).trans ht))
  have htLb : 2 * L + b ≤ t := (le_max_right _ _).trans ((le_max_left _ _).trans ht)
  have ht1L : (1 - 2 * L) / b ≤ t := (le_max_right _ _).trans ht
  have ht1 : 1 ≤ t := by linarith
  have ht_pos : 0 < t := by linarith
  have h1t_ge1 : 1 ≤ 1 + t := by linarith
  have hlog_ge1 : 1 ≤ Real.log t := one_le_log_of_three_le ht3
  have hlog_ratio : Real.log (2 * L + b * t) ≤ 2 * Real.log t :=
    log_linear_le_two_mul_log hL hb (max_le (by linarith) htLb)
  have hlog2L_nn : 0 ≤ Real.log (2 * L + b * t) := by
    have h1 := (div_le_iff₀ hb).mp ht1L
    exact Real.log_nonneg (by linarith)
  have hinv_f : 1 / supercriticalF t ≤ t ^ (-2 : ℝ) := by
    rw [supercriticalF_def, one_div, ← Real.rpow_natCast, ← Real.rpow_neg (by linarith)]
    push_cast
    exact Real.rpow_le_rpow_of_nonpos ht_pos (by linarith) (by norm_num)
  have hgf_eq : supercriticalG t ^ 2 / supercriticalF t ^ 2 = 1 / supercriticalF t := by
    rw [supercriticalF_def, supercriticalG_def]; field_simp [show (1 + t) ≠ 0 by linarith]
  have hm := hmaster t ht_star'
  rw [hgf_eq] at hm
  have h1 : 4 * A₀ * (1 / supercriticalF t) * Real.log (2 * L + b * t) ≤
      (8 * A₀) * (t ^ (-2 : ℝ) * Real.log t) := by
    calc 4 * A₀ * (1 / supercriticalF t) * Real.log (2 * L + b * t)
        ≤ 4 * A₀ * (t ^ (-2 : ℝ)) * (2 * Real.log t) := by
          gcongr
      _ = (8 * A₀) * (t ^ (-2 : ℝ) * Real.log t) := by ring
  have h2 : C_star2 * (2 / supercriticalF t) * (∫ x, ‖u₀ x‖ ^ 2) ≤
      (2 * C_star2 * (∫ x, ‖u₀ x‖ ^ 2)) * (t ^ (-2 : ℝ) * Real.log t) := by
    have hle : 1 / supercriticalF t ≤ t ^ (-2 : ℝ) * Real.log t :=
      hinv_f.trans (le_mul_of_one_le_right (Real.rpow_nonneg ht_pos.le _) hlog_ge1)
    calc C_star2 * (2 / supercriticalF t) * (∫ x, ‖u₀ x‖ ^ 2)
        = (2 * C_star2 * (∫ x, ‖u₀ x‖ ^ 2)) * (1 / supercriticalF t) := by ring
      _ ≤ (2 * C_star2 * (∫ x, ‖u₀ x‖ ^ 2)) * (t ^ (-2 : ℝ) * Real.log t) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
  have h3 : (2 * lemma23Const a b V supercriticalF supercriticalG u t₀) / supercriticalF t ≤
      (2 * K0) * (t ^ (-2 : ℝ) * Real.log t) := by
    have hconst : 2 * lemma23Const a b V supercriticalF supercriticalG u t₀ ≤ K0 := by
      dsimp only [K0]; linarith [le_max_right (0 : ℝ) (lemma23Const a b V supercriticalF
        supercriticalG u t₀)]
    have hle : 1 / supercriticalF t ≤ t ^ (-2 : ℝ) * Real.log t :=
      hinv_f.trans (le_mul_of_one_le_right (Real.rpow_nonneg ht_pos.le _) hlog_ge1)
    calc (2 * lemma23Const a b V supercriticalF supercriticalG u t₀) / supercriticalF t
        = (2 * lemma23Const a b V supercriticalF supercriticalG u t₀) * (1 / supercriticalF t)
          := by ring
      _ ≤ K0 * (1 / supercriticalF t) :=
          mul_le_mul_of_nonneg_right hconst (by rw [supercriticalF_def]; positivity)
      _ ≤ (2 * K0) * (t ^ (-2 : ℝ) * Real.log t) := by
          have : K0 ≤ 2 * K0 := by linarith
          calc K0 * (1 / supercriticalF t) ≤ K0 * (t ^ (-2 : ℝ) * Real.log t) :=
                mul_le_mul_of_nonneg_left hle hK0_nn
            _ ≤ (2 * K0) * (t ^ (-2 : ℝ) * Real.log t) :=
                mul_le_mul_of_nonneg_right this (mul_nonneg (Real.rpow_nonneg ht_pos.le _) (by
                  linarith))
  have h4 : C_star2 * (2 / supercriticalF t) * (M_inf ^ 2 +
      (∫ y, ‖u₁ y + V y • u₀ y‖) ^ 2 * Real.log (2 * L + b * t)) ≤
      (4 * C_star2 * (M_inf ^ 2 + (∫ y, ‖u₁ y + V y • u₀ y‖) ^ 2)) * (t ^ (-2 : ℝ) * Real.log
        t) := by
    have hinner : M_inf ^ 2 + (∫ y, ‖u₁ y + V y • u₀ y‖) ^ 2 * Real.log (2 * L + b * t) ≤
        2 * (M_inf ^ 2 + (∫ y, ‖u₁ y + V y • u₀ y‖) ^ 2) * Real.log t := by
      nlinarith [sq_nonneg M_inf]
    calc C_star2 * (2 / supercriticalF t) * (M_inf ^ 2 +
          (∫ y, ‖u₁ y + V y • u₀ y‖) ^ 2 * Real.log (2 * L + b * t))
        = (2 * C_star2 * (1 / supercriticalF t)) * (M_inf ^ 2 +
            (∫ y, ‖u₁ y + V y • u₀ y‖) ^ 2 * Real.log (2 * L + b * t)) := by ring
      _ ≤ (2 * C_star2 * (t ^ (-2 : ℝ))) *
            (2 * (M_inf ^ 2 + (∫ y, ‖u₁ y + V y • u₀ y‖) ^ 2) * Real.log t) := by
          gcongr
      _ = (4 * C_star2 * (M_inf ^ 2 + (∫ y, ‖u₁ y + V y • u₀ y‖) ^ 2)) * (t ^ (-2 : ℝ) *
        Real.log t) := by
          ring
  have hC_ge : 8 * A₀ + 4 * C_star2 * ((∫ x, ‖u₀ x‖ ^ 2) + M_inf ^ 2 +
      (∫ y, ‖u₁ y + V y • u₀ y‖) ^ 2) + 2 * K0 ≤ C := le_max_right _ _
  have hsum : (8 * A₀) * (t ^ (-2 : ℝ) * Real.log t) +
      (2 * C_star2 * (∫ x, ‖u₀ x‖ ^ 2)) * (t ^ (-2 : ℝ) * Real.log t) +
      (2 * K0) * (t ^ (-2 : ℝ) * Real.log t) +
      (4 * C_star2 * (M_inf ^ 2 + (∫ y, ‖u₁ y + V y • u₀ y‖) ^ 2)) * (t ^ (-2 : ℝ) * Real.log t) ≤
      C * (t ^ (-2 : ℝ) * Real.log t) := by
    have hcoeff : 8 * A₀ + 2 * C_star2 * (∫ x, ‖u₀ x‖ ^ 2) + 2 * K0 +
        4 * C_star2 * (M_inf ^ 2 + (∫ y, ‖u₁ y + V y • u₀ y‖) ^ 2) ≤ C := by
      have : 0 ≤ 2 * C_star2 * (∫ x, ‖u₀ x‖ ^ 2) := by positivity
      linarith
    have htl_nn : 0 ≤ t ^ (-2 : ℝ) * Real.log t :=
      mul_nonneg (Real.rpow_nonneg ht_pos.le _) (by linarith)
    calc _ = (8 * A₀ + 2 * C_star2 * (∫ x, ‖u₀ x‖ ^ 2) + 2 * K0 +
            4 * C_star2 * (M_inf ^ 2 + (∫ y, ‖u₁ y + V y • u₀ y‖) ^ 2)) *
            (t ^ (-2 : ℝ) * Real.log t) := by ring
      _ ≤ C * (t ^ (-2 : ℝ) * Real.log t) := mul_le_mul_of_nonneg_right hcoeff htl_nn
  linarith

/-- **Theorem 1.1 (subcritical/borderline damping regime `b < V₀ ≤ 2b`).**
For `b < V₀ ≤ 2b` and any `0 < δ < (V₀ - b) / b`, the total elastic energy decays as
`E_u(t) = O(t^{-(V₀/b) + δ} log t)`. -/
theorem theorem_1_1_subcritical {a b L V₀ M_inf δ : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hL : 0 < L) (hV₀_lo : b < V₀) (hV₀_hi : V₀ ≤ 2 * b)
    (hδ_pos : 0 < δ) (hδ_hi : δ < (V₀ - b) / b) (hM : 0 ≤ M_inf)
    {V : E2 → ℝ} (hV : HasCriticalDampingBounds V₀ V)
    {u₀ u₁ : E2 → E2} {u : ℝ → E2 → E2}
    (hcauchy : IsSmoothElasticWaveCauchy a b V u₀ u₁ u)
    (hsupp : HasInitialSupportRadius L u₀ u₁)
    (hbound : ∀ y, ‖u₁ y + V y • u₀ y‖ ≤ M_inf) :
    ∃ C > 0, ∃ T ≥ 1, ∀ t ≥ T,
      elasticEnergy a b u t ≤ C * (t ^ (-(V₀ / b) + δ) * Real.log t) := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  obtain ⟨t₀, C₁, C₂, C₃, ht₀, hC₁, hC₂, hC₃, hf_cd, hg_cd, hg0, h_i, h_ii, h_iii, h_iv, h_v⟩ :=
    lemma_2_4_subcritical hb hV₀_lo hV₀_hi hδ_pos hδ_hi hV
  let γ := V₀ / b - δ
  have hγ_gt1 : 1 < γ := by
    dsimp only [γ]; rw [lt_sub_iff_add_lt, lt_div_iff₀ hb]
    have h1 := (lt_div_iff₀ hb).mp hδ_hi; linarith
  have hγ_le2 : γ < 2 := by
    dsimp only [γ]
    have hV₀_div : V₀ / b ≤ 2 := (div_le_iff₀ hb).mpr (by linarith)
    linarith
  have hγ_coeff : (V₀ - b * δ) / (2 * b) = γ / 2 := by
    dsimp only [γ]; field_simp [hb.ne']
  have hf_pos : ∀ t ≥ t₀, 0 < subcriticalF V₀ b δ t := fun t ht ↦ by
    rw [subcriticalF_def]; exact Real.rpow_pos_of_pos (by linarith) _
  have hg_nn : ∀ t ≥ t₀, 0 ≤ subcriticalG V₀ b δ t := fun t ht ↦ by
    rw [subcriticalG_def, hγ_coeff]
    exact mul_nonneg (by linarith) (Real.rpow_nonneg (by linarith) _)
  obtain ⟨A₀, C_star2, hA₀_nn, hC_star2, t_star, ht_star, hmaster⟩ :=
    energy_decay_master_ineq ha hab hL (by linarith) hM ht₀ hC₁ hC₂ hC₃
      hV hcauchy hsupp hbound hf_cd hg_cd hg0 hf_pos hg_nn h_i h_ii h_iii h_iv h_v
  let K0 := 2 * max 0 (lemma23Const a b V (subcriticalF V₀ b δ) (subcriticalG V₀ b δ) u t₀)
  let C := max 1 (8 * A₀ * (γ / 2) ^ 2 + 4 * C_star2 *
    ((∫ x, ‖u₀ x‖ ^ 2) + M_inf ^ 2 + (∫ y, ‖u₁ y + V y • u₀ y‖) ^ 2) + 2 * K0)
  let T := max (max (max t_star 3) (2 * L + b)) ((1 - 2 * L) / b)
  have hu0_nn : 0 ≤ ∫ x, ‖u₀ x‖ ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
  have hL1_nn : 0 ≤ (∫ y, ‖u₁ y + V y • u₀ y‖) ^ 2 := sq_nonneg _
  have hK0_nn : 0 ≤ K0 := by positivity
  refine ⟨C, lt_of_lt_of_le zero_lt_one (le_max_left _ _), T,
    le_trans (by norm_num : (1 : ℝ) ≤ 3)
      ((le_max_right t_star 3).trans ((le_max_left _ _).trans (le_max_left _ _))),
    fun t ht ↦ ?_⟩
  have ht_star' : t_star ≤ t :=
    (le_max_left t_star 3).trans ((le_max_left _ _).trans ((le_max_left _ _).trans ht))
  have ht3 : 3 ≤ t :=
    (le_max_right t_star 3).trans ((le_max_left _ _).trans ((le_max_left _ _).trans ht))
  have htLb : 2 * L + b ≤ t := (le_max_right _ _).trans ((le_max_left _ _).trans ht)
  have ht1L : (1 - 2 * L) / b ≤ t := (le_max_right _ _).trans ht
  have ht_pos : 0 < t := by linarith
  have h1t_pos : 0 < 1 + t := by linarith
  have hlog_ge1 : 1 ≤ Real.log t := one_le_log_of_three_le ht3
  have hlog_ratio : Real.log (2 * L + b * t) ≤ 2 * Real.log t :=
    log_linear_le_two_mul_log hL hb (max_le (by linarith) htLb)
  have hlog2L_nn : 0 ≤ Real.log (2 * L + b * t) := by
    have h1 := (div_le_iff₀ hb).mp ht1L
    exact Real.log_nonneg (by linarith)
  have hexp_neg : -(V₀ / b) + δ = -γ := by dsimp only [γ]; ring
  have hinv_f : 1 / subcriticalF V₀ b δ t ≤ t ^ (-(V₀ / b) + δ) := by
    rw [subcriticalF_def, hexp_neg, one_div, ← Real.rpow_neg h1t_pos.le]
    exact Real.rpow_le_rpow_of_nonpos ht_pos (by linarith) (by linarith)
  have hgf_le : subcriticalG V₀ b δ t ^ 2 / subcriticalF V₀ b δ t ^ 2 ≤
      (γ / 2) ^ 2 * (1 / subcriticalF V₀ b δ t) := by
    rw [subcriticalF_def, subcriticalG_def, hγ_coeff]
    have hsplit : (1 + t) ^ (V₀ / b - δ) = (1 + t) * (1 + t) ^ (V₀ / b - 1 - δ) := by
      have he : V₀ / b - δ = 1 + (V₀ / b - 1 - δ) := by ring
      rw [he, Real.rpow_add h1t_pos, Real.rpow_one]
    have hpow_pos : 0 < (1 + t) ^ (V₀ / b - 1 - δ) := Real.rpow_pos_of_pos h1t_pos _
    have hdiv_eq : ((γ / 2) * (1 + t) ^ (V₀ / b - 1 - δ)) ^ 2 /
        ((1 + t) * (1 + t) ^ (V₀ / b - 1 - δ)) ^ 2 =
        (γ / 2) ^ 2 / (1 + t) ^ 2 := by
      field_simp [hpow_pos.ne', h1t_pos.ne']
    rw [hsplit]
    have h1t_pow : (1 + t) ^ (V₀ / b - δ) ≤ (1 + t) ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by dsimp only [γ] at hγ_le2; linarith)
    rw [show (1 + t) ^ (2 : ℝ) = (1 + t) ^ (2 : ℕ) by norm_cast] at h1t_pow
    have hinv_le : 1 / (1 + t) ^ (2 : ℕ) ≤
        1 / ((1 + t) * (1 + t) ^ (V₀ / b - 1 - δ)) := by
      rw [← hsplit]
      exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos h1t_pos _) h1t_pow
    calc ((γ / 2) * (1 + t) ^ (V₀ / b - 1 - δ)) ^ 2 /
          ((1 + t) * (1 + t) ^ (V₀ / b - 1 - δ)) ^ 2
        = (γ / 2) ^ 2 * (1 / (1 + t) ^ (2 : ℕ)) := by rw [hdiv_eq]; ring
      _ ≤ (γ / 2) ^ 2 * (1 / ((1 + t) * (1 + t) ^ (V₀ / b - 1 - δ))) :=
          mul_le_mul_of_nonneg_left hinv_le (sq_nonneg _)
  have hm := hmaster t ht_star'
  have h1 : 4 * A₀ * (subcriticalG V₀ b δ t ^ 2 / subcriticalF V₀ b δ t ^ 2) *
      Real.log (2 * L + b * t) ≤
      (8 * A₀ * (γ / 2) ^ 2) * (t ^ (-(V₀ / b) + δ) * Real.log t) := by
    have hgf' : subcriticalG V₀ b δ t ^ 2 / subcriticalF V₀ b δ t ^ 2 ≤
        (γ / 2) ^ 2 * t ^ (-(V₀ / b) + δ) :=
      hgf_le.trans (mul_le_mul_of_nonneg_left hinv_f (sq_nonneg _))
    calc 4 * A₀ * (subcriticalG V₀ b δ t ^ 2 / subcriticalF V₀ b δ t ^ 2) *
          Real.log (2 * L + b * t)
        ≤ 4 * A₀ * ((γ / 2) ^ 2 * t ^ (-(V₀ / b) + δ)) * (2 * Real.log t) := by
          gcongr
      _ = (8 * A₀ * (γ / 2) ^ 2) * (t ^ (-(V₀ / b) + δ) * Real.log t) := by ring
  have h2 : C_star2 * (2 / subcriticalF V₀ b δ t) * (∫ x, ‖u₀ x‖ ^ 2) ≤
      (2 * C_star2 * (∫ x, ‖u₀ x‖ ^ 2)) * (t ^ (-(V₀ / b) + δ) * Real.log t) := by
    have hle : 1 / subcriticalF V₀ b δ t ≤ t ^ (-(V₀ / b) + δ) * Real.log t :=
      hinv_f.trans (le_mul_of_one_le_right (Real.rpow_nonneg ht_pos.le _) hlog_ge1)
    calc C_star2 * (2 / subcriticalF V₀ b δ t) * (∫ x, ‖u₀ x‖ ^ 2)
        = (2 * C_star2 * (∫ x, ‖u₀ x‖ ^ 2)) * (1 / subcriticalF V₀ b δ t) := by ring
      _ ≤ (2 * C_star2 * (∫ x, ‖u₀ x‖ ^ 2)) * (t ^ (-(V₀ / b) + δ) * Real.log t) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
  have h3 : (2 * lemma23Const a b V (subcriticalF V₀ b δ) (subcriticalG V₀ b δ) u t₀) /
      subcriticalF V₀ b δ t ≤ (2 * K0) * (t ^ (-(V₀ / b) + δ) * Real.log t) := by
    have hconst : 2 * lemma23Const a b V (subcriticalF V₀ b δ) (subcriticalG V₀ b δ) u t₀ ≤ K0 := by
      dsimp only [K0]
      linarith [le_max_right (0 : ℝ)
        (lemma23Const a b V (subcriticalF V₀ b δ) (subcriticalG V₀ b δ) u t₀)]
    have hle : 1 / subcriticalF V₀ b δ t ≤ t ^ (-(V₀ / b) + δ) * Real.log t :=
      hinv_f.trans (le_mul_of_one_le_right (Real.rpow_nonneg ht_pos.le _) hlog_ge1)
    calc (2 * lemma23Const a b V (subcriticalF V₀ b δ) (subcriticalG V₀ b δ) u t₀) /
          subcriticalF V₀ b δ t
        = (2 * lemma23Const a b V (subcriticalF V₀ b δ) (subcriticalG V₀ b δ) u t₀) *
            (1 / subcriticalF V₀ b δ t) := by ring
      _ ≤ K0 * (1 / subcriticalF V₀ b δ t) :=
          mul_le_mul_of_nonneg_right hconst (one_div_nonneg.mpr (hf_pos t (ht_star.trans
            ht_star')).le)
      _ ≤ (2 * K0) * (t ^ (-(V₀ / b) + δ) * Real.log t) := by
          have : K0 ≤ 2 * K0 := by linarith
          calc K0 * (1 / subcriticalF V₀ b δ t) ≤ K0 * (t ^ (-(V₀ / b) + δ) * Real.log t) :=
                mul_le_mul_of_nonneg_left hle hK0_nn
            _ ≤ (2 * K0) * (t ^ (-(V₀ / b) + δ) * Real.log t) :=
                mul_le_mul_of_nonneg_right this (mul_nonneg (Real.rpow_nonneg ht_pos.le _) (by
                  linarith))
  have h4 : C_star2 * (2 / subcriticalF V₀ b δ t) * (M_inf ^ 2 +
      (∫ y, ‖u₁ y + V y • u₀ y‖) ^ 2 * Real.log (2 * L + b * t)) ≤
      (4 * C_star2 * (M_inf ^ 2 + (∫ y, ‖u₁ y + V y • u₀ y‖) ^ 2)) *
        (t ^ (-(V₀ / b) + δ) * Real.log t) := by
    have hinner : M_inf ^ 2 + (∫ y, ‖u₁ y + V y • u₀ y‖) ^ 2 * Real.log (2 * L + b * t) ≤
        2 * (M_inf ^ 2 + (∫ y, ‖u₁ y + V y • u₀ y‖) ^ 2) * Real.log t := by
      nlinarith [sq_nonneg M_inf]
    calc C_star2 * (2 / subcriticalF V₀ b δ t) * (M_inf ^ 2 +
          (∫ y, ‖u₁ y + V y • u₀ y‖) ^ 2 * Real.log (2 * L + b * t))
        = (2 * C_star2 * (1 / subcriticalF V₀ b δ t)) * (M_inf ^ 2 +
            (∫ y, ‖u₁ y + V y • u₀ y‖) ^ 2 * Real.log (2 * L + b * t)) := by ring
      _ ≤ (2 * C_star2 * (t ^ (-(V₀ / b) + δ))) *
            (2 * (M_inf ^ 2 + (∫ y, ‖u₁ y + V y • u₀ y‖) ^ 2) * Real.log t) := by
          gcongr
      _ = (4 * C_star2 * (M_inf ^ 2 + (∫ y, ‖u₁ y + V y • u₀ y‖) ^ 2)) *
            (t ^ (-(V₀ / b) + δ) * Real.log t) := by ring
  have hC_ge : 8 * A₀ * (γ / 2) ^ 2 + 4 * C_star2 * ((∫ x, ‖u₀ x‖ ^ 2) + M_inf ^ 2 +
      (∫ y, ‖u₁ y + V y • u₀ y‖) ^ 2) + 2 * K0 ≤ C := le_max_right _ _
  have hsum : (8 * A₀ * (γ / 2) ^ 2) * (t ^ (-(V₀ / b) + δ) * Real.log t) +
      (2 * C_star2 * (∫ x, ‖u₀ x‖ ^ 2)) * (t ^ (-(V₀ / b) + δ) * Real.log t) +
      (2 * K0) * (t ^ (-(V₀ / b) + δ) * Real.log t) +
      (4 * C_star2 * (M_inf ^ 2 + (∫ y, ‖u₁ y + V y • u₀ y‖) ^ 2)) *
        (t ^ (-(V₀ / b) + δ) * Real.log t) ≤
      C * (t ^ (-(V₀ / b) + δ) * Real.log t) := by
    have hcoeff : 8 * A₀ * (γ / 2) ^ 2 + 2 * C_star2 * (∫ x, ‖u₀ x‖ ^ 2) + 2 * K0 +
        4 * C_star2 * (M_inf ^ 2 + (∫ y, ‖u₁ y + V y • u₀ y‖) ^ 2) ≤ C := by
      have : 0 ≤ 2 * C_star2 * (∫ x, ‖u₀ x‖ ^ 2) := by positivity
      linarith
    have htl_nn : 0 ≤ t ^ (-(V₀ / b) + δ) * Real.log t :=
      mul_nonneg (Real.rpow_nonneg ht_pos.le _) (by linarith)
    calc _ = (8 * A₀ * (γ / 2) ^ 2 + 2 * C_star2 * (∫ x, ‖u₀ x‖ ^ 2) + 2 * K0 +
            4 * C_star2 * (M_inf ^ 2 + (∫ y, ‖u₁ y + V y • u₀ y‖) ^ 2)) *
            (t ^ (-(V₀ / b) + δ) * Real.log t) := by ring
      _ ≤ C * (t ^ (-(V₀ / b) + δ) * Real.log t) := mul_le_mul_of_nonneg_right hcoeff htl_nn
  linarith

/-- **Theorem 1.1.** Main energy decay theorem for the two-dimensional
critically damped elastic wave system `(1.1)`–`(1.2)` under `(1.5)`–`(1.6)`:
- if `V₀ > 2b`, then `E_u(t) = O(t^{-2} log t)` as `t → ∞`;
- if `b < V₀ ≤ 2b`, then `E_u(t) = O(t^{-(V₀/b) + δ} log t)` as `t → ∞` for every small `δ > 0`. -/
theorem theorem_1_1 {a b L V₀ M_inf : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hL : 0 < L) (hV₀ : b < V₀) (hM : 0 ≤ M_inf)
    {V : E2 → ℝ} (hV : HasCriticalDampingBounds V₀ V)
    {u₀ u₁ : E2 → E2} {u : ℝ → E2 → E2}
    (hcauchy : IsSmoothElasticWaveCauchy a b V u₀ u₁ u)
    (hsupp : HasInitialSupportRadius L u₀ u₁)
    (hbound : ∀ y, ‖u₁ y + V y • u₀ y‖ ≤ M_inf) :
    (2 * b < V₀ → ∃ C > 0, ∃ T ≥ 1, ∀ t ≥ T,
      elasticEnergy a b u t ≤ C * (t ^ (-2 : ℝ) * Real.log t)) ∧
    (V₀ ≤ 2 * b → ∀ δ > 0, δ < (V₀ - b) / b → ∃ C > 0, ∃ T ≥ 1, ∀ t ≥ T,
      elasticEnergy a b u t ≤ C * (t ^ (-(V₀ / b) + δ) * Real.log t)) :=
  ⟨fun hgt ↦ theorem_1_1_supercritical ha hab hL hgt hM hV hcauchy hsupp hbound,
   fun hle δ hδ0 hδ1 ↦
     theorem_1_1_subcritical (δ := δ) ha hab hL hV₀ hle hδ0 hδ1 hM hV hcauchy hsupp hbound⟩

/-! ### Compiling Counterexamples for Source Discrepancies -/

/-- Counterexample demonstrating the typographical error in printed `(2.3)`:
for `f(t) = 1 + t`, `g(t) = 0`, `V(x) = 1`, `a = 1`, `b = 2`, the true dissipation integrand in
`(2.4)` has coefficient `(1/2)(2 V f - f_t - 2 g) = (1/2)(2(1 + t) - 1) = t + 1/2`,
whereas printed `(2.3)` has `-f(t)/2 + f(t)V(x)/2 = 0` at `t = 0`. -/
theorem erratum_eq_2_3_counterexample :
    let f : ℝ → ℝ := fun t ↦ 1 + t
    let V0 : ℝ := 1
    (1 / 2 : ℝ) * (2 * V0 * f 0 - deriv f 0) ≠ -(f 0 / 2) + f 0 * V0 / 2 := by
  intro f V0
  have hd : deriv f 0 = 1 := ((hasDerivAt_id (0 : ℝ)).const_add (1 : ℝ)).deriv
  dsimp only [f, V0]
  rw [hd]
  norm_num

/-- Counterexample demonstrating that dropping `-log(2L)` in `(2.25)` and Lemma 2.7 requires `L
≥ 1/2`: for `L = 1/4`, `b = 1`, and `t = 0`,
`log(2L + b t) - log(2L) = 0 > -log 2 = log(2L + b t)`. -/
theorem erratum_lemma_2_7_counterexample :
    let L : ℝ := 1 / 4
    let b : ℝ := 1
    let t : ℝ := 0
    Real.log (2 * L + b * t) < Real.log (2 * L + b * t) - Real.log (2 * L) := by
  intro L b t
  dsimp only [L, b, t]
  norm_num
  exact Real.log_neg (by norm_num) (by norm_num)

end Papers.arxiv_2503_06854

end

