module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramzi May, "On the convergence of a
   perturbed one dimensional Mann's process", arXiv:2504.16154 (v2),
   https://arxiv.org/abs/2504.16154v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_16154.ContinuousOmegaLimit
public import PaperLib.Analysis.FixedPoint.KrasnoselskiiAveraging
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Convergence of the Perturbed Continuous-Time Mann Process

This module formalizes the continuous-time convergence theorem for the perturbed Mann ordinary
differential equation together with a concrete nonlinear multi-fixed-point witness verifying
non-vacuity of all hypotheses.

The formalization omits the redundant pointwise ratio assumption $r(t)/\theta(t) \to 0$ as well
as the redundant self-map assumption $f([0, 1]) \subseteq [0, 1]$ (since $x([0, \infty)) \subseteq
[0, 1]$ is already given), and relaxes $C^1$ regularity of $x$ to `DifferentiableOn ℝ x (Ici 0)`
(continuity of the derivative follows directly from the differential equation).

## Main declarations

- `continuousMann_tendsto_fixedPoint`: any $[0, 1]$-valued differentiable trajectory satisfying
  $x'(t) + \theta(t) x(t) = \theta(t) f(x(t)) + r(t)$ on $[0, \infty)$ with continuous
  $f : [0, 1] \to \mathbb{R}$, continuous $\theta \ge 0$ having divergent improper integral
  $\int_0^\infty \theta(t)\,dt$, and continuous $r$ having convergent improper integral
  $\int_0^\infty r(t)\,dt$, converges as $t \to \infty$ to a fixed point of $f$ in $[0, 1]$.
- `continuousMann_witness`: explicit non-degenerate witness on $f(z) = \frac{3}{2} z (1 - z)$
  with fixed-point set $\{0, \frac{1}{3}\}$, $\theta(t) = (t + 1)^{-1}$, and
  $x(t) = \frac{1}{3} + \frac{1}{3}(t + 1)^{-2} \to \frac{1}{3}$.

## Source correspondence

- `GJM_2026.tex` (`arXiv:2504.16154v2`), Section 1 Theorem 1.4 and Section 3 (proof of Theorem 1.4).
-/

public section

open Filter Set Topology MeasureTheory

namespace Papers.arxiv_2504_16154

section Helpers

private lemma continuousOn_intervalIntegrable_of_Ici {g : ℝ → ℝ}
    (hg : ContinuousOn g (Ici 0)) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    IntervalIntegrable g volume u v := by
  refine (hg.mono ?_).intervalIntegrable
  intro t ht
  rw [mem_uIcc] at ht
  rcases ht with ⟨h₁, _⟩ | ⟨h₁, _⟩
  · exact hu.trans h₁
  · exact hv.trans h₁

private lemma integral_ode_eq_sub {f θ r x : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc 0 1))
    (hθ_cont : ContinuousOn θ (Ici 0))
    (hr_cont : ContinuousOn r (Ici 0))
    (hx_maps : MapsTo x (Ici 0) (Icc 0 1))
    (hx_diff : DifferentiableOn ℝ x (Ici 0))
    (hx_ode : ∀ t ∈ Ici 0, derivWithin x (Ici 0) t + θ t * x t = θ t * f (x t) + r t)
    {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) :
    (∫ t in u..v, θ t * (f (x t) - x t)) + ∫ t in u..v, r t = x v - x u := by
  let g : ℝ → ℝ := fun t ↦ θ t * (f (x t) - x t)
  have hx_cont : ContinuousOn x (Ici 0) := hx_diff.continuousOn
  have hfx_cont : ContinuousOn (fun t ↦ f (x t)) (Ici 0) :=
    hf_cont.comp hx_cont hx_maps
  have hg_cont : ContinuousOn g (Ici 0) :=
    hθ_cont.mul (hfx_cont.sub hx_cont)
  have hderiv : ∀ t ∈ uIcc u v, HasDerivAt x (g t + r t) t := by
    intro t ht
    rw [uIcc_of_le huv] at ht
    have ht_pos : 0 < t := hu.trans_le ht.1
    have hnhds : Ici (0 : ℝ) ∈ 𝓝 t := Ici_mem_nhds ht_pos
    have hdiff_at : DifferentiableAt ℝ x t :=
      (hx_diff t ht_pos.le).differentiableAt hnhds
    have hderiv_eq : deriv x t = derivWithin x (Ici 0) t :=
      (hdiff_at.hasDerivAt.hasDerivWithinAt.derivWithin
        (uniqueDiffWithinAt_of_mem_nhds hnhds)).symm
    have hode := hx_ode t ht_pos.le
    have hg_eq : g t + r t = deriv x t := by
      dsimp [g]
      linarith [hderiv_eq]
    exact hg_eq ▸ hdiff_at.hasDerivAt
  have h_int_sum :
      ∫ t in u..v, (g t + r t) = x v - x u :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (continuousOn_intervalIntegrable_of_Ici (hg_cont.add hr_cont) hu.le (hu.le.trans huv))
  have hg_int := continuousOn_intervalIntegrable_of_Ici hg_cont hu.le (hu.le.trans huv)
  have hr_int := continuousOn_intervalIntegrable_of_Ici hr_cont hu.le (hu.le.trans huv)
  rw [← intervalIntegral.integral_add hg_int hr_int]
  exact h_int_sum

private lemma integral_sub_eq_sub_zero {g : ℝ → ℝ}
    (hg : ContinuousOn g (Ici 0)) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    ∫ t in u..v, g t = (∫ t in (0 : ℝ)..v, g t) - ∫ t in (0 : ℝ)..u, g t := by
  have h0u := continuousOn_intervalIntegrable_of_Ici hg le_rfl hu
  have huv := continuousOn_intervalIntegrable_of_Ici hg hu hv
  have h_add := intervalIntegral.integral_add_adjacent_intervals h0u huv
  exact eq_sub_of_add_eq' h_add

private lemma exists_tail_integral_abs_lt {r : ℝ → ℝ}
    (hr_cont : ContinuousOn r (Ici 0))
    (hr_conv : ∃ L : ℝ, Tendsto (fun T ↦ ∫ t in (0 : ℝ)..T, r t) atTop (𝓝 L))
    {η : ℝ} (hη : 0 < η) :
    ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ ⦃s τ : ℝ⦄, T₀ < s → s ≤ τ → |∫ t in s..τ, r t| < η := by
  obtain ⟨L, hL⟩ := hr_conv
  obtain ⟨T₁, hT₁⟩ := Metric.tendsto_atTop.mp hL (η / 2) (half_pos hη)
  refine ⟨max T₁ 1, lt_of_lt_of_le zero_lt_one (le_max_right T₁ 1), fun s τ hs hst ↦ ?_⟩
  have hs0 : 0 ≤ s := (lt_of_lt_of_le zero_lt_one ((le_max_right T₁ 1).trans hs.le)).le
  have hτ0 : 0 ≤ τ := hs0.trans hst
  have hs_ge : T₁ ≤ s := (le_max_left T₁ 1).trans hs.le
  have hτ_ge : T₁ ≤ τ := hs_ge.trans hst
  rw [integral_sub_eq_sub_zero hr_cont hs0 hτ0]
  have h1 := hT₁ τ hτ_ge
  have h2 := hT₁ s hs_ge
  rw [Real.dist_eq] at h1 h2
  calc
    |(∫ t in (0 : ℝ)..τ, r t) - ∫ t in (0 : ℝ)..s, r t|
        = |((∫ t in (0 : ℝ)..τ, r t) - L) - ((∫ t in (0 : ℝ)..s, r t) - L)| := by ring_nf
    _ ≤ |(∫ t in (0 : ℝ)..τ, r t) - L| + |(∫ t in (0 : ℝ)..s, r t) - L| := abs_sub _ _
    _ < η / 2 + η / 2 := add_lt_add h1 h2
    _ = η := add_halves η

private lemma exists_tendsto_integral_of_bddAbove {θ : ℝ → ℝ}
    (hθ_cont : ContinuousOn θ (Ici 0)) (hθ_nonneg : ∀ t ∈ Ici 0, 0 ≤ θ t)
    {T₀ M : ℝ} (hT₀ : 0 ≤ T₀)
    (hM : ∀ T ≥ T₀, ∫ t in T₀..T, θ t ≤ M) :
    ∃ L : ℝ, Tendsto (fun T ↦ ∫ t in (0 : ℝ)..T, θ t) atTop (𝓝 L) := by
  let F : ℝ → ℝ := fun T ↦ ∫ t in (0 : ℝ)..T, θ t
  have hF_mono : MonotoneOn F (Ici 0) := by
    intro u hu v hv huv
    have hsub : ∫ t in u..v, θ t = F v - F u :=
      integral_sub_eq_sub_zero hθ_cont hu hv
    have hnonneg : 0 ≤ ∫ t in u..v, θ t := by
      refine intervalIntegral.integral_nonneg huv fun t ht ↦ ?_
      exact hθ_nonneg t (hu.trans ht.1)
    linarith
  have hF_bdd : BddAbove (F '' Ici 0) := by
    refine ⟨max (F T₀) (F T₀ + M), ?_⟩
    rintro _ ⟨T, hT, rfl⟩
    rcases le_total T T₀ with hTT₀ | hT₀T
    · exact (hF_mono hT hT₀ hTT₀).trans (le_max_left _ _)
    · have hsub : ∫ t in T₀..T, θ t = F T - F T₀ :=
        integral_sub_eq_sub_zero hθ_cont hT₀ (hT₀.trans hT₀T)
      have hle : F T ≤ F T₀ + M := by linarith [hM T hT₀T]
      exact hle.trans (le_max_right _ _)
  have hS_ne : (F '' Ici 0).Nonempty := ⟨F 0, 0, mem_Ici.mpr le_rfl, rfl⟩
  let L : ℝ := sSup (F '' Ici 0)
  refine ⟨L, tendsto_order.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩⟩
  · obtain ⟨_, ⟨t₁, ht₁, rfl⟩, hat₁⟩ := exists_lt_of_lt_csSup hS_ne ha
    refine eventually_atTop.mpr ⟨t₁, fun T hT ↦ ?_⟩
    exact hat₁.trans_le (hF_mono ht₁ (ht₁.trans hT) hT)
  · refine eventually_atTop.mpr ⟨0, fun T hT ↦ ?_⟩
    exact (le_csSup hF_bdd ⟨T, hT, rfl⟩).trans_lt hb

end Helpers

/-- Convergence theorem for the perturbed continuous-time Mann process: if
$f : [0, 1] \to \mathbb{R}$ is continuous, $\theta : [0, \infty) \to [0, \infty)$ is continuous
with $\int_0^\infty \theta(t)\,dt = \infty$, $r : [0, \infty) \to \mathbb{R}$ is continuous with
$\int_0^\infty r(t)\,dt$ convergent, and $x : [0, \infty) \to [0, 1]$ is differentiable and solves
$x'(t) + \theta(t) x(t) = \theta(t) f(x(t)) + r(t)$ on $[0, \infty)$, then $x(t)$ converges as
$t \to \infty$ to a fixed point of $f$ in $[0, 1]$. -/
theorem continuousMann_tendsto_fixedPoint
    {f θ r x : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc 0 1))
    (hθ_cont : ContinuousOn θ (Ici 0))
    (hθ_nonneg : ∀ t ∈ Ici 0, 0 ≤ θ t)
    (hr_cont : ContinuousOn r (Ici 0))
    (hx_maps : MapsTo x (Ici 0) (Icc 0 1))
    (hx_diff : DifferentiableOn ℝ x (Ici 0))
    (hx_ode : ∀ t ∈ Ici 0, derivWithin x (Ici 0) t + θ t * x t = θ t * f (x t) + r t)
    (hθ_div : ¬ ∃ L : ℝ, Tendsto (fun T ↦ ∫ t in (0 : ℝ)..T, θ t) atTop (𝓝 L))
    (hr_conv : ∃ L : ℝ, Tendsto (fun T ↦ ∫ t in (0 : ℝ)..T, r t) atTop (𝓝 L)) :
    ∃ p ∈ Icc (0 : ℝ) 1, Function.IsFixedPt f p ∧ Tendsto x atTop (𝓝 p) := by
  have hx_cont : ContinuousOn x (Ici 0) := hx_diff.continuousOn
  have hbdd : Bornology.IsBounded (x '' Ici 0) :=
    isBounded_image_Ici_of_mapsTo hx_maps
  obtain ⟨a, b, hab, hω⟩ := exists_Icc_eq_odeOmegaLimitSet_of_isBounded hx_cont hbdd
  have hω_sub : Icc a b ⊆ Icc 0 1 := hω ▸ odeOmegaLimitSet_subset_Icc_of_mapsTo hx_maps
  have ha0 : 0 ≤ a := (hω_sub (left_mem_Icc.mpr hab)).1
  have hb1 : b ≤ 1 := (hω_sub (right_mem_Icc.mpr hab)).2
  have ha_eq_b : a = b := by
    by_contra hne
    have hab_lt : a < b := lt_of_le_of_ne hab hne
    have hfix_open : ∀ w ∈ Ioo a b, f w = w := by
      intro w hw
      have hw01 : w ∈ Ioo (0 : ℝ) 1 := ⟨ha0.trans_lt hw.1, hw.2.trans_le hb1⟩
      have hf_at : ContinuousAt f w :=
        hf_cont.continuousAt (Icc_mem_nhds hw01.1 hw01.2)
      by_contra hfw_ne
      rcases lt_or_gt_of_ne hfw_ne with hfw_lt | hfw_gt
      · have hsub_neg : ∀ᶠ z in 𝓝 w, f z - z < 0 :=
          (hf_at.sub continuousAt_id).eventually (Iio_mem_nhds (sub_neg.mpr hfw_lt))
        have hnhds : {z : ℝ | f z - z < 0} ∩ Ioo a b ∈ 𝓝 w :=
          inter_mem hsub_neg (Ioo_mem_nhds hw.1 hw.2)
        obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.mp hnhds
        let δ : ℝ := ρ / 2
        have hδ : 0 < δ := half_pos hρ
        have hIcc_sub : Icc (w - δ) (w + δ) ⊆ {z : ℝ | f z - z < 0} ∩ Ioo a b := by
          intro z hz
          refine hball ?_
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          dsimp [δ] at hz
          constructor <;> linarith [hz.1, hz.2]
        have hac : a < w - δ := (hIcc_sub (left_mem_Icc.mpr (by linarith))).2.1
        have hcd : w - δ < w + δ := by linarith
        have hdb : w + δ < b := (hIcc_sub (right_mem_Icc.mpr (by linarith))).2.2
        obtain ⟨T₀, hT₀, htail⟩ := exists_tail_integral_abs_lt hr_cont hr_conv hδ
        obtain ⟨s₁, τ₁, _, _, hs₁, hst₁, _, _, hin₁, _, hxs₁, hxτ₁, _, _⟩ :=
          exists_crossing_times_of_odeOmegaLimitSet_eq_Icc hx_cont hω hac hcd hdb hT₀
        have hint_ode := integral_ode_eq_sub hf_cont hθ_cont hr_cont hx_maps hx_diff hx_ode
          (hT₀.trans hs₁) hst₁.le
        have hint_nonpos : ∫ t in s₁..τ₁, θ t * (f (x t) - x t) ≤ 0 := by
          have hneg : 0 ≤ ∫ t in s₁..τ₁, -(θ t * (f (x t) - x t)) := by
            refine intervalIntegral.integral_nonneg hst₁.le fun t ht ↦ ?_
            have ht0 : t ∈ Ici (0 : ℝ) := (hT₀.trans hs₁).le.trans ht.1
            have hfx_neg : f (x t) - x t < 0 := (hIcc_sub (hin₁ t ht)).1
            rw [← mul_neg]
            exact mul_nonneg (hθ_nonneg t ht0) (neg_nonneg.mpr hfx_neg.le)
          rw [intervalIntegral.integral_neg] at hneg
          linarith
        have hr_lt : ∫ t in s₁..τ₁, r t < δ :=
          (le_abs_self _).trans_lt (htail hs₁ hst₁.le)
        linarith
      · have hsub_pos : ∀ᶠ z in 𝓝 w, 0 < f z - z :=
          (hf_at.sub continuousAt_id).eventually (Ioi_mem_nhds (sub_pos.mpr hfw_gt))
        have hnhds : {z : ℝ | 0 < f z - z} ∩ Ioo a b ∈ 𝓝 w :=
          inter_mem hsub_pos (Ioo_mem_nhds hw.1 hw.2)
        obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.mp hnhds
        let δ : ℝ := ρ / 2
        have hδ : 0 < δ := half_pos hρ
        have hIcc_sub : Icc (w - δ) (w + δ) ⊆ {z : ℝ | 0 < f z - z} ∩ Ioo a b := by
          intro z hz
          refine hball ?_
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          dsimp [δ] at hz
          constructor <;> linarith [hz.1, hz.2]
        have hac : a < w - δ := (hIcc_sub (left_mem_Icc.mpr (by linarith))).2.1
        have hcd : w - δ < w + δ := by linarith
        have hdb : w + δ < b := (hIcc_sub (right_mem_Icc.mpr (by linarith))).2.2
        obtain ⟨T₀, hT₀, htail⟩ := exists_tail_integral_abs_lt hr_cont hr_conv hδ
        obtain ⟨_, _, s₂, τ₂, _, _, hs₂, hst₂, _, hin₂, _, _, hxs₂, hxτ₂⟩ :=
          exists_crossing_times_of_odeOmegaLimitSet_eq_Icc hx_cont hω hac hcd hdb hT₀
        have hint_ode := integral_ode_eq_sub hf_cont hθ_cont hr_cont hx_maps hx_diff hx_ode
          (hT₀.trans hs₂) hst₂.le
        have hint_nonneg : 0 ≤ ∫ t in s₂..τ₂, θ t * (f (x t) - x t) := by
          refine intervalIntegral.integral_nonneg hst₂.le fun t ht ↦ ?_
          have ht0 : t ∈ Ici (0 : ℝ) := (hT₀.trans hs₂).le.trans ht.1
          have hfx_pos : 0 < f (x t) - x t := (hIcc_sub (hin₂ t ht)).1
          exact mul_nonneg (hθ_nonneg t ht0) hfx_pos.le
        have hr_gt : -δ < ∫ t in s₂..τ₂, r t :=
          (abs_lt.mp (htail hs₂ hst₂.le)).1
        linarith
    let c : ℝ := (a + b) / 2
    let α : ℝ := (b - a) / 4
    have hα : 0 < α := by dsimp [α]; linarith
    have hac : a < c - α := by dsimp [c, α]; linarith
    have hcd : c - α < c + α := by linarith
    have hdb : c + α < b := by dsimp [c, α]; linarith
    obtain ⟨T₁, hT₁, htail⟩ := exists_tail_integral_abs_lt hr_cont hr_conv hα
    obtain ⟨s₁, τ₁, _, _, hs₁, hst₁, _, _, hin₁, _, hxs₁, hxτ₁, _, _⟩ :=
      exists_crossing_times_of_odeOmegaLimitSet_eq_Icc hx_cont hω hac hcd hdb hT₁
    have hint_ode := integral_ode_eq_sub hf_cont hθ_cont hr_cont hx_maps hx_diff hx_ode
      (hT₁.trans hs₁) hst₁.le
    have hint_zero : ∫ t in s₁..τ₁, θ t * (f (x t) - x t) = 0 := by
      have hcongr : ∀ t ∈ uIcc s₁ τ₁, θ t * (f (x t) - x t) = 0 := by
        intro t ht
        rw [uIcc_of_le hst₁.le] at ht
        have hxt_in : x t ∈ Ioo a b :=
          ⟨hac.trans_le (hin₁ t ht).1, (hin₁ t ht).2.trans_lt hdb⟩
        rw [hfix_open (x t) hxt_in, sub_self, mul_zero]
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]
    have hr_lt : ∫ t in s₁..τ₁, r t < α :=
      (le_abs_self _).trans_lt (htail hs₁ hst₁.le)
    linarith
  let p : ℝ := a
  have hω_sing : ODE.omegaLimitSet x = {p} := by
    rw [hω, ← ha_eq_b, Icc_self]
  have hp_mem : p ∈ Icc (0 : ℝ) 1 := hω_sub (left_mem_Icc.mpr hab)
  have hx_lim : Tendsto x atTop (𝓝 p) :=
    tendsto_of_odeOmegaLimitSet_eq_singleton hbdd hω_sing
  refine ⟨p, hp_mem, ?_, hx_lim⟩
  have hx_within : Tendsto x atTop (𝓝[Icc 0 1] p) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within x hx_lim ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact hx_maps ht
  have hfx_lim : Tendsto (fun t ↦ f (x t)) atTop (𝓝 (f p)) :=
    (hf_cont p hp_mem).tendsto.comp hx_within
  have hsub_lim : Tendsto (fun t ↦ f (x t) - x t) atTop (𝓝 (f p - p)) :=
    hfx_lim.sub hx_lim
  obtain ⟨Lr, hLr⟩ := hr_conv
  obtain ⟨T₃, hT₃⟩ := Metric.tendsto_atTop.mp hLr 1 zero_lt_one
  have hr_bound : ∀ ⦃T₀ T : ℝ⦄, 0 ≤ T₀ → T₃ ≤ T₀ → T₀ ≤ T → |∫ t in T₀..T, r t| ≤ 2 := by
    intro T₀ T hT₀_nonneg hT₀_ge hT₀T
    rw [integral_sub_eq_sub_zero hr_cont hT₀_nonneg (hT₀_nonneg.trans hT₀T)]
    have h1 : |(∫ t in (0 : ℝ)..T, r t) - Lr| < 1 := by
      simpa [Real.dist_eq] using hT₃ T (hT₀_ge.trans hT₀T)
    have h2 : |(∫ t in (0 : ℝ)..T₀, r t) - Lr| < 1 := by
      simpa [Real.dist_eq] using hT₃ T₀ hT₀_ge
    calc
      |(∫ t in (0 : ℝ)..T, r t) - ∫ t in (0 : ℝ)..T₀, r t|
          = |((∫ t in (0 : ℝ)..T, r t) - Lr) - ((∫ t in (0 : ℝ)..T₀, r t) - Lr)| := by
              ring_nf
      _ ≤ |(∫ t in (0 : ℝ)..T, r t) - Lr| + |(∫ t in (0 : ℝ)..T₀, r t) - Lr| := abs_sub _ _
      _ ≤ 1 + 1 := add_le_add h1.le h2.le
      _ = 2 := by norm_num
  by_contra hp_ne
  change f p ≠ p at hp_ne
  have hfx_cont : ContinuousOn (fun t ↦ f (x t)) (Ici 0) :=
    hf_cont.comp hx_cont hx_maps
  have hg_cont : ContinuousOn (fun t ↦ θ t * (f (x t) - x t)) (Ici 0) :=
    hθ_cont.mul (hfx_cont.sub hx_cont)
  rcases lt_or_gt_of_ne hp_ne with hfp_lt | hfp_gt
  · let ε : ℝ := (p - f p) / 2
    have hε : 0 < ε := by dsimp [ε]; linarith
    obtain ⟨T₂, hT₂⟩ := eventually_atTop.mp
      (hsub_lim.eventually (Iio_mem_nhds (show f p - p < -ε by dsimp [ε]; linarith)))
    let T₄ : ℝ := max (max T₂ T₃) 1
    have hT₄_pos : 0 < T₄ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hT₄_T₂ : T₂ ≤ T₄ := (le_max_left T₂ T₃).trans (le_max_left _ _)
    have hT₄_T₃ : T₃ ≤ T₄ := (le_max_right T₂ T₃).trans (le_max_left _ _)
    have hM : ∀ T ≥ T₄, ∫ t in T₄..T, θ t ≤ 3 / ε := by
      intro T hT
      have hint_ode := integral_ode_eq_sub hf_cont hθ_cont hr_cont hx_maps hx_diff hx_ode
        hT₄_pos hT
      have hint_mono :
          ∫ t in T₄..T, θ t * (f (x t) - x t) ≤ ∫ t in T₄..T, (-ε) * θ t := by
        refine intervalIntegral.integral_mono_on hT
          (continuousOn_intervalIntegrable_of_Ici hg_cont hT₄_pos.le (hT₄_pos.le.trans hT))
          (continuousOn_intervalIntegrable_of_Ici (continuousOn_const.mul hθ_cont)
            hT₄_pos.le (hT₄_pos.le.trans hT)) fun t ht ↦ ?_
        have hfx_le : f (x t) - x t ≤ -ε := (hT₂ t (hT₄_T₂.trans ht.1)).le
        have hθ_t := hθ_nonneg t (hT₄_pos.le.trans ht.1)
        nlinarith
      rw [intervalIntegral.integral_const_mul] at hint_mono
      have hr_le : ∫ t in T₄..T, r t ≤ 2 :=
        (le_abs_self _).trans (hr_bound hT₄_pos.le hT₄_T₃ hT)
      have hx_T₄ : x T₄ ∈ Icc 0 1 := hx_maps hT₄_pos.le
      have hx_T : x T ∈ Icc 0 1 := hx_maps (hT₄_pos.le.trans hT)
      have hprod : ε * ∫ t in T₄..T, θ t ≤ 3 := by
        linarith [hx_T₄.2, hx_T.1]
      exact (le_div_iff₀' hε).mpr hprod
    exact hθ_div (exists_tendsto_integral_of_bddAbove hθ_cont hθ_nonneg hT₄_pos.le hM)
  · let ε : ℝ := (f p - p) / 2
    have hε : 0 < ε := by dsimp [ε]; linarith
    obtain ⟨T₂, hT₂⟩ := eventually_atTop.mp
      (hsub_lim.eventually (Ioi_mem_nhds (show ε < f p - p by dsimp [ε]; linarith)))
    let T₄ : ℝ := max (max T₂ T₃) 1
    have hT₄_pos : 0 < T₄ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hT₄_T₂ : T₂ ≤ T₄ := (le_max_left T₂ T₃).trans (le_max_left _ _)
    have hT₄_T₃ : T₃ ≤ T₄ := (le_max_right T₂ T₃).trans (le_max_left _ _)
    have hM : ∀ T ≥ T₄, ∫ t in T₄..T, θ t ≤ 3 / ε := by
      intro T hT
      have hint_ode := integral_ode_eq_sub hf_cont hθ_cont hr_cont hx_maps hx_diff hx_ode
        hT₄_pos hT
      have hint_mono :
          ∫ t in T₄..T, ε * θ t ≤ ∫ t in T₄..T, θ t * (f (x t) - x t) := by
        refine intervalIntegral.integral_mono_on hT
          (continuousOn_intervalIntegrable_of_Ici (continuousOn_const.mul hθ_cont)
            hT₄_pos.le (hT₄_pos.le.trans hT))
          (continuousOn_intervalIntegrable_of_Ici hg_cont hT₄_pos.le (hT₄_pos.le.trans hT))
          fun t ht ↦ ?_
        have hfx_ge : ε ≤ f (x t) - x t := (hT₂ t (hT₄_T₂.trans ht.1)).le
        have hθ_t := hθ_nonneg t (hT₄_pos.le.trans ht.1)
        nlinarith
      rw [intervalIntegral.integral_const_mul] at hint_mono
      have hr_ge : -2 ≤ ∫ t in T₄..T, r t := by
        linarith [(abs_le.mp (hr_bound hT₄_pos.le hT₄_T₃ hT)).1]
      have hx_T₄ : x T₄ ∈ Icc 0 1 := hx_maps hT₄_pos.le
      have hx_T : x T ∈ Icc 0 1 := hx_maps (hT₄_pos.le.trans hT)
      have hprod : ε * ∫ t in T₄..T, θ t ≤ 3 := by
        linarith [hx_T₄.1, hx_T.2]
      exact (le_div_iff₀' hε).mpr hprod
    exact hθ_div (exists_tendsto_integral_of_bddAbove hθ_cont hθ_nonneg hT₄_pos.le hM)

private lemma tendsto_one_div_mul_add_one_pow {c : ℝ} (hc : 0 < c) {k : ℕ} (hk : k ≠ 0) :
    Tendsto (fun t : ℝ ↦ 1 / (c * (t + 1) ^ k)) atTop (𝓝 0) := by
  have hbase : Tendsto (fun t : ℝ ↦ t + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_id
  have hpow : Tendsto (fun t : ℝ ↦ (t + 1) ^ k) atTop atTop :=
    (tendsto_pow_atTop hk).comp hbase
  exact tendsto_const_nhds.div_atTop (hpow.const_mul_atTop hc)

/-- Non-degenerate intended-domain witness for `continuousMann_tendsto_fixedPoint` on the
nonlinear multi-fixed-point map $f(z) = \frac{3}{2} z (1 - z)$ with fixed points $\{0, 1/3\}$,
$\theta(t) = (t + 1)^{-1}$, $x(t) = \frac{1}{3} + \frac{1}{3}(t + 1)^{-2}$, and explicit
perturbation $r(t) = -\frac{1}{2}(t + 1)^{-3} + \frac{1}{6}(t + 1)^{-5}$. -/
theorem continuousMann_witness :
    let f : ℝ → ℝ := fun z ↦ (3 / 2) * z * (1 - z)
    let θ : ℝ → ℝ := fun t ↦ 1 / (t + 1)
    let r : ℝ → ℝ := fun t ↦ -(1 / (2 * (t + 1) ^ 3)) + 1 / (6 * (t + 1) ^ 5)
    let x : ℝ → ℝ := fun t ↦ 1 / 3 + 1 / (3 * (t + 1) ^ 2)
    fixedPointsOn (Icc 0 1) f = {0, 1 / 3} ∧
      ContinuousOn f (Icc 0 1) ∧
      MapsTo f (Icc 0 1) (Icc 0 1) ∧
      ContinuousOn θ (Ici 0) ∧
      (∀ t ∈ Ici 0, 0 ≤ θ t) ∧
      ContinuousOn r (Ici 0) ∧
      MapsTo x (Ici 0) (Icc 0 1) ∧
      DifferentiableOn ℝ x (Ici 0) ∧
      (∀ t ∈ Ici 0, derivWithin x (Ici 0) t + θ t * x t = θ t * f (x t) + r t) ∧
      (¬ ∃ L : ℝ, Tendsto (fun T ↦ ∫ t in (0 : ℝ)..T, θ t) atTop (𝓝 L)) ∧
      (∃ L : ℝ, Tendsto (fun T ↦ ∫ t in (0 : ℝ)..T, r t) atTop (𝓝 L)) ∧
      Tendsto (fun t ↦ r t / θ t) atTop (𝓝 0) ∧
      ((1 / 3 : ℝ) ∈ Icc 0 1 ∧ Function.IsFixedPt f (1 / 3) ∧ Tendsto x atTop (𝓝 (1 / 3))) := by
  intro f θ r x
  have hfix_set : fixedPointsOn (Icc 0 1) f = {0, 1 / 3} := by
    ext z
    simp only [mem_fixedPointsOn_iff, mem_Icc, Function.IsFixedPt, mem_insert_iff,
      mem_singleton_iff, f]
    constructor
    · rintro ⟨_, hfz⟩
      have hprod : z * (1 - 3 * z) = 0 := by linarith
      rcases mul_eq_zero.mp hprod with hz | hz
      · exact Or.inl hz
      · right; linarith
    · rintro (rfl | rfl) <;> norm_num
  have hf_cont : ContinuousOn f (Icc 0 1) := by
    dsimp [f]
    fun_prop
  have hf_maps : MapsTo f (Icc 0 1) (Icc 0 1) := by
    intro z hz
    dsimp [f]
    refine ⟨by nlinarith [hz.1, hz.2], ?_⟩
    nlinarith [sq_nonneg (z - 1 / 2)]
  have hpos_add : ∀ t ∈ Ici (0 : ℝ), 0 < t + 1 := fun t ht ↦ by linarith [mem_Ici.mp ht]
  have hθ_cont : ContinuousOn θ (Ici 0) :=
    continuousOn_const.div (continuousOn_id.add continuousOn_const) fun t ht ↦
      (hpos_add t ht).ne'
  have hθ_nonneg : ∀ t ∈ Ici 0, 0 ≤ θ t := fun t ht ↦ by
    dsimp [θ]
    exact div_nonneg zero_le_one (hpos_add t ht).le
  have hr_cont : ContinuousOn r (Ici 0) := by
    dsimp [r]
    refine ContinuousOn.add (ContinuousOn.neg ?_) ?_
    · exact continuousOn_const.div
        (continuousOn_const.mul ((continuousOn_id.add continuousOn_const).pow 3))
        fun t ht ↦ mul_ne_zero two_ne_zero (pow_ne_zero 3 (hpos_add t ht).ne')
    · exact continuousOn_const.div
        (continuousOn_const.mul ((continuousOn_id.add continuousOn_const).pow 5))
        fun t ht ↦ mul_ne_zero (by norm_num) (pow_ne_zero 5 (hpos_add t ht).ne')
  have hx_maps : MapsTo x (Ici 0) (Icc 0 1) := by
    intro t ht
    dsimp [x]
    have h1 : (1 : ℝ) ≤ t + 1 := by linarith [mem_Ici.mp ht]
    have hsq : 1 ≤ (t + 1) ^ 2 := by nlinarith
    have hpos : 0 < 1 / (3 * (t + 1) ^ 2) := by positivity
    have hle : 1 / (3 * (t + 1) ^ 2) ≤ 1 / 3 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    exact ⟨by linarith, by linarith⟩
  have hx_hasDeriv : ∀ t ∈ Ici (0 : ℝ), HasDerivAt x (-(2 / (3 * (t + 1) ^ 3))) t := by
    intro t ht
    have hne : t + 1 ≠ 0 := (hpos_add t ht).ne'
    have hu : HasDerivAt (fun s : ℝ ↦ s + 1) 1 t := (hasDerivAt_id t).add_const 1
    have hpow : HasDerivAt (fun s : ℝ ↦ 3 * (s + 1) ^ 2) (3 * (2 * (t + 1) ^ 1 * 1)) t :=
      (hu.pow 2).const_mul 3
    have hinv :
        HasDerivAt x (-(3 * (2 * (t + 1) ^ 1 * 1)) / (3 * (t + 1) ^ 2) ^ 2) t := by
      have h0 := (hpow.inv (mul_ne_zero three_ne_zero (pow_ne_zero 2 hne))).const_add (1 / 3)
      exact h0.congr_of_eventuallyEq
        (Eventually.of_forall fun s ↦ by simp only [x, one_div, Pi.inv_apply])
    have hval :
        -(3 * (2 * (t + 1) ^ 1 * 1)) / (3 * (t + 1) ^ 2) ^ 2 = -(2 / (3 * (t + 1) ^ 3)) := by
      field_simp
    rwa [hval] at hinv
  have hx_diff : DifferentiableOn ℝ x (Ici 0) :=
    fun t ht ↦ (hx_hasDeriv t ht).differentiableAt.differentiableWithinAt
  have hx_ode : ∀ t ∈ Ici 0, derivWithin x (Ici 0) t + θ t * x t = θ t * f (x t) + r t := by
    intro t ht
    have hderiv_eq : derivWithin x (Ici 0) t = -(2 / (3 * (t + 1) ^ 3)) :=
      (hx_hasDeriv t ht).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 t ht)
    rw [hderiv_eq]
    have hne : t + 1 ≠ 0 := (hpos_add t ht).ne'
    dsimp [f, θ, r, x]
    field_simp
    ring
  have hθ_div : ¬ ∃ L : ℝ, Tendsto (fun T ↦ ∫ t in (0 : ℝ)..T, θ t) atTop (𝓝 L) := by
    have hlog_eq : ∀ T ≥ (0 : ℝ), ∫ t in (0 : ℝ)..T, θ t = Real.log (T + 1) := by
      intro T hT
      have hderiv : ∀ t ∈ uIcc (0 : ℝ) T, HasDerivAt (fun s ↦ Real.log (s + 1)) (θ t) t := by
        intro t ht
        rw [uIcc_of_le hT] at ht
        have hpos : 0 < t + 1 := by linarith [ht.1]
        have hu : HasDerivAt (fun s : ℝ ↦ s + 1) 1 t := (hasDerivAt_id t).add_const 1
        convert (hu.log hpos.ne') using 1
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (continuousOn_intervalIntegrable_of_Ici hθ_cont le_rfl hT)
      simpa using hftc
    have hθ_top : Tendsto (fun T ↦ ∫ t in (0 : ℝ)..T, θ t) atTop atTop := by
      have hlog_top : Tendsto (fun T : ℝ ↦ Real.log (T + 1)) atTop atTop :=
        Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_right atTop 1 tendsto_id)
      refine hlog_top.congr' ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
      exact (hlog_eq T hT).symm
    rintro ⟨L, hL⟩
    exact not_tendsto_atTop_of_tendsto_nhds hL hθ_top
  have hr_conv : ∃ L : ℝ, Tendsto (fun T ↦ ∫ t in (0 : ℝ)..T, r t) atTop (𝓝 L) := by
    let R : ℝ → ℝ := fun t ↦ 1 / (4 * (t + 1) ^ 2) - 1 / (24 * (t + 1) ^ 4)
    have hR_deriv : ∀ t ∈ Ici (0 : ℝ), HasDerivAt R (r t) t := by
      intro t ht
      have hne : t + 1 ≠ 0 := (hpos_add t ht).ne'
      have hu : HasDerivAt (fun s : ℝ ↦ s + 1) 1 t := (hasDerivAt_id t).add_const 1
      have h1 := ((hu.pow 2).const_mul 4).inv (mul_ne_zero four_ne_zero (pow_ne_zero 2 hne))
      have h2 := ((hu.pow 4).const_mul 24).inv (mul_ne_zero (by norm_num) (pow_ne_zero 4 hne))
      have hsub : HasDerivAt R
          (-(4 * (↑2 * (t + 1) ^ (2 - 1) * 1)) / (4 * (t + 1) ^ 2) ^ 2 -
            -(24 * (↑4 * (t + 1) ^ (4 - 1) * 1)) / (24 * (t + 1) ^ 4) ^ 2) t :=
        (h1.sub h2).congr_of_eventuallyEq
          (Eventually.of_forall fun s ↦ by
            simp only [R, one_div, Pi.sub_apply, Pi.inv_apply, Pi.pow_apply])
      have hval :
          -(4 * (↑2 * (t + 1) ^ (2 - 1) * 1)) / (4 * (t + 1) ^ 2) ^ 2 -
            -(24 * (↑4 * (t + 1) ^ (4 - 1) * 1)) / (24 * (t + 1) ^ 4) ^ 2 = r t := by
        dsimp [r]
        field_simp
        ring
      rwa [hval] at hsub
    have hR_eq : ∀ T ≥ (0 : ℝ), ∫ t in (0 : ℝ)..T, r t = R T - R 0 := by
      intro T hT
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt ?_
        (continuousOn_intervalIntegrable_of_Ici hr_cont le_rfl hT)
      intro t ht
      rw [uIcc_of_le hT] at ht
      exact hR_deriv t ht.1
    have hR_lim : Tendsto R atTop (𝓝 0) := by
      have h1 := tendsto_one_div_mul_add_one_pow (by norm_num : (0 : ℝ) < 4)
        (by norm_num : 2 ≠ 0)
      have h2 := tendsto_one_div_mul_add_one_pow (by norm_num : (0 : ℝ) < 24)
        (by norm_num : 4 ≠ 0)
      simpa [R] using h1.sub h2
    refine ⟨-R 0, ?_⟩
    have hlim : Tendsto (fun T : ℝ ↦ R T - R 0) atTop (𝓝 (0 - R 0)) :=
      hR_lim.sub tendsto_const_nhds
    rw [zero_sub] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
    exact (hR_eq T hT).symm
  have hratio : Tendsto (fun t ↦ r t / θ t) atTop (𝓝 0) := by
    have h1 := (tendsto_one_div_mul_add_one_pow (by norm_num : (0 : ℝ) < 2)
      (by norm_num : 2 ≠ 0)).neg
    have h2 := tendsto_one_div_mul_add_one_pow (by norm_num : (0 : ℝ) < 6)
      (by norm_num : 4 ≠ 0)
    have hsum : Tendsto (fun t : ℝ ↦ -(1 / (2 * (t + 1) ^ 2)) + 1 / (6 * (t + 1) ^ 4))
        atTop (𝓝 0) := by
      simpa using h1.add h2
    refine hsum.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have hne : t + 1 ≠ 0 := (hpos_add t ht).ne'
    dsimp [r, θ]
    field_simp
  have hx_lim : Tendsto x atTop (𝓝 (1 / 3)) := by
    have h1 := tendsto_one_div_mul_add_one_pow (by norm_num : (0 : ℝ) < 3) (by norm_num : 2 ≠ 0)
    simpa [x] using (tendsto_const_nhds (x := (1 / 3 : ℝ))).add h1
  obtain ⟨p, hp_mem, hp_fix, hp_lim⟩ :=
    continuousMann_tendsto_fixedPoint hf_cont hθ_cont hθ_nonneg hr_cont
      hx_maps hx_diff hx_ode hθ_div hr_conv
  have hp_eq : p = 1 / 3 := tendsto_nhds_unique hp_lim hx_lim
  refine ⟨hfix_set, hf_cont, hf_maps, hθ_cont, hθ_nonneg, hr_cont, hx_maps, hx_diff, hx_ode,
    hθ_div, hr_conv, hratio, ?_⟩
  exact ⟨hp_eq ▸ hp_mem, hp_eq ▸ hp_fix, hx_lim⟩

end Papers.arxiv_2504_16154
