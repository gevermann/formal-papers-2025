module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minghong Han, Bingsong Long, Hairong Yuan,
   "Uniqueness of transonic shock solutions in general approximate nozzles for steady potential
   flow", arXiv:2508.16904, https://arxiv.org/abs/2508.16904v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2508_16904.Defs
public import Papers.arxiv_2508_16904.GasDynamics

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue
import Papers.arxiv_2508_16904.GraphGreen

/-!
# Background Transonic Shock Solutions and Non-Uniqueness

Construction and analysis of one-dimensional symmetric background transonic shock solutions on
an axisymmetric manifold `M = [a, b] × S¹` with metric `G = (dx¹)² + n(x¹)² (dx²)²` and its
specialization to the unit 2-sphere `S²` (`n(θ) = sin θ`):
- background supersonic and subsonic velocity branches, exit speed, and piecewise smooth velocity
  potentials;
- ODE satisfaction, `C²` regularity, and potential flow PDE vanishing;
- existence of symmetric background transonic shock solutions on general axisymmetric nozzles and
  on `S²`;
- necessity of a shock connecting supersonic inflow to subsonic outflow;
- non-uniqueness of background shock positions for fixed boundary speeds (`d u₁ / d x_b = 0`) and
  equivalence to the algebraic mass-flux system.
-/

public section

namespace Papers.arxiv_2508_16904

open Filter MeasureTheory Metric Set Topology

/-! ### Background velocity and potential definitions -/

/-- Background supersonic velocity profile `u⁻(t)` solving `F(u⁻(t)) n(t) = F(u₀) n(a)`. -/
noncomputable def bgSupersonicVel (γ c₀ a : ℝ) (n : ℝ → ℝ) (u₀ t : ℝ) : ℝ :=
  supersonicRoot γ c₀ (massFlux γ c₀ u₀ * n a / n t)

/-- Background subsonic velocity profile `u⁺(t)` solving `F(u⁺(t)) n(t) = F(u₀) n(a)`. -/
noncomputable def bgSubsonicVel (γ c₀ a : ℝ) (n : ℝ → ℝ) (u₀ t : ℝ) : ℝ :=
  subsonicRoot γ c₀ (massFlux γ c₀ u₀ * n a / n t)

/-- Background subsonic exit speed `u₁ = u⁺(b)` determined by `u₀`, `a`, `b`, and `n`. -/
noncomputable def bgExitSpeed (γ c₀ a b : ℝ) (n : ℝ → ℝ) (u₀ : ℝ) : ℝ :=
  bgSubsonicVel γ c₀ a n u₀ b

/-- Upstream (supersonic) background velocity potential `φ⁻(t) = ∫_a^t u⁻(s) ds`. -/
noncomputable def bgSupersonicPot (γ c₀ a : ℝ) (n : ℝ → ℝ) (u₀ t : ℝ) : ℝ :=
  ∫ s in a..t, bgSupersonicVel γ c₀ a n u₀ s

/-- Downstream (subsonic) background velocity potential matching `φ⁻` at `x_b`. -/
noncomputable def bgSubsonicPot (γ c₀ a : ℝ) (n : ℝ → ℝ) (u₀ x_b t : ℝ) : ℝ :=
  bgSupersonicPot γ c₀ a n u₀ x_b + ∫ s in x_b..t, bgSubsonicVel γ c₀ a n u₀ s

/-- Piecewise smooth background transonic shock potential with shock at `x_b`. -/
noncomputable def bgPotential (γ c₀ a : ℝ) (n : ℝ → ℝ) (u₀ x_b t : ℝ) : ℝ :=
  if t ≤ x_b then bgSupersonicPot γ c₀ a n u₀ t else bgSubsonicPot γ c₀ a n u₀ x_b t

/-- Exit speed obtained by evolving the supersonic flow to shock location `x_b`, jumping via
Rankine-Hugoniot, and integrating the subsonic branch to `b`. -/
noncomputable def bgExitSpeedFromShock (γ c₀ a b : ℝ) (n : ℝ → ℝ) (u₀ x_b : ℝ) : ℝ :=
  subsonicRoot γ c₀
    (massFlux γ c₀ (rhJump γ c₀ (bgSupersonicVel γ c₀ a n u₀ x_b)) * n x_b / n b)

lemma bgSupersonicVel_def (γ c₀ a : ℝ) (n : ℝ → ℝ) (u₀ t : ℝ) :
    bgSupersonicVel γ c₀ a n u₀ t =
      supersonicRoot γ c₀ (massFlux γ c₀ u₀ * n a / n t) := by rfl

lemma bgSubsonicVel_def (γ c₀ a : ℝ) (n : ℝ → ℝ) (u₀ t : ℝ) :
    bgSubsonicVel γ c₀ a n u₀ t =
      subsonicRoot γ c₀ (massFlux γ c₀ u₀ * n a / n t) := by rfl

lemma bgExitSpeed_def (γ c₀ a b : ℝ) (n : ℝ → ℝ) (u₀ : ℝ) :
    bgExitSpeed γ c₀ a b n u₀ = bgSubsonicVel γ c₀ a n u₀ b := by rfl

lemma bgSupersonicPot_def (γ c₀ a : ℝ) (n : ℝ → ℝ) (u₀ t : ℝ) :
    bgSupersonicPot γ c₀ a n u₀ t = ∫ s in a..t, bgSupersonicVel γ c₀ a n u₀ s := by rfl

lemma bgSubsonicPot_def (γ c₀ a : ℝ) (n : ℝ → ℝ) (u₀ x_b t : ℝ) :
    bgSubsonicPot γ c₀ a n u₀ x_b t =
      bgSupersonicPot γ c₀ a n u₀ x_b + ∫ s in x_b..t, bgSubsonicVel γ c₀ a n u₀ s := by rfl

lemma bgPotential_def (γ c₀ a : ℝ) (n : ℝ → ℝ) (u₀ x_b t : ℝ) :
    bgPotential γ c₀ a n u₀ x_b t =
      if t ≤ x_b then bgSupersonicPot γ c₀ a n u₀ t
      else bgSubsonicPot γ c₀ a n u₀ x_b t := by rfl

lemma bgExitSpeedFromShock_def (γ c₀ a b : ℝ) (n : ℝ → ℝ) (u₀ x_b : ℝ) :
    bgExitSpeedFromShock γ c₀ a b n u₀ x_b =
      subsonicRoot γ c₀
        (massFlux γ c₀ (rhJump γ c₀ (bgSupersonicVel γ c₀ a n u₀ x_b)) * n x_b / n b) := by rfl

/-! ### Background velocity bounds, mass-flux conservation, ODE, and regularity -/

private lemma metric_lt {a b : ℝ} {n : ℝ → ℝ} (hn : IsValidNozzleMetric a b n) : a < b :=
  ((isValidNozzleMetric_iff a b n).mp hn).1

private lemma metric_cd {a b : ℝ} {n : ℝ → ℝ} (hn : IsValidNozzleMetric a b n) :
    ∀ t ∈ Set.Icc a b, ContDiffAt ℝ 2 n t :=
  ((isValidNozzleMetric_iff a b n).mp hn).2.1

private lemma metric_pos {a b : ℝ} {n : ℝ → ℝ} (hn : IsValidNozzleMetric a b n) :
    ∀ t ∈ Set.Icc a b, 0 < n t :=
  ((isValidNozzleMetric_iff a b n).mp hn).2.2

private lemma bgFlux_bounds {γ c₀ a b u₀ t : ℝ} {n : ℝ → ℝ}
    (hγ : 1 < γ) (hc₀ : 0 < c₀) (hn : IsValidNozzleMetric a b n)
    (hu₀ : u₀ ∈ Set.Ioo (critSonicSpeed γ c₀) (maxSpeed γ c₀))
    (hnc : NonChokingCondition γ c₀ a b n u₀) (ht : t ∈ Set.Icc a b) :
    0 < massFlux γ c₀ u₀ * n a / n t ∧
      massFlux γ c₀ u₀ * n a / n t < massFlux γ c₀ (critSonicSpeed γ c₀) := by
  have hna : 0 < n a := metric_pos hn a ⟨le_rfl, (metric_lt hn).le⟩
  have hnt : 0 < n t := metric_pos hn t ht
  have hF₀ : 0 < massFlux γ c₀ u₀ :=
    massFlux_pos hγ ((critSonicSpeed_pos hγ hc₀).trans hu₀.1) hu₀.2
  exact ⟨div_pos (mul_pos hF₀ hna) hnt,
    (div_lt_iff₀ hnt).mpr (((nonChokingCondition_iff γ c₀ a b n u₀).mp hnc) t ht)⟩

/-- The background supersonic velocity lies in `(c_*, u_max)` throughout `[a, b]`. -/
theorem bgSupersonicVel_mem {γ c₀ a b u₀ : ℝ} {n : ℝ → ℝ}
    (hγ : 1 < γ) (hc₀ : 0 < c₀) (hn : IsValidNozzleMetric a b n)
    (hu₀ : u₀ ∈ Set.Ioo (critSonicSpeed γ c₀) (maxSpeed γ c₀))
    (hnc : NonChokingCondition γ c₀ a b n u₀) :
    ∀ t ∈ Set.Icc a b,
      bgSupersonicVel γ c₀ a n u₀ t ∈ Set.Ioo (critSonicSpeed γ c₀) (maxSpeed γ c₀) := by
  intro t ht
  have hm := bgFlux_bounds hγ hc₀ hn hu₀ hnc ht
  rw [bgSupersonicVel_def]
  exact supersonicRoot_mem hγ hc₀ hm.1 hm.2

/-- The background subsonic velocity lies in `(0, c_*)` throughout `[a, b]`. -/
theorem bgSubsonicVel_mem {γ c₀ a b u₀ : ℝ} {n : ℝ → ℝ}
    (hγ : 1 < γ) (hc₀ : 0 < c₀) (hn : IsValidNozzleMetric a b n)
    (hu₀ : u₀ ∈ Set.Ioo (critSonicSpeed γ c₀) (maxSpeed γ c₀))
    (hnc : NonChokingCondition γ c₀ a b n u₀) :
    ∀ t ∈ Set.Icc a b,
      bgSubsonicVel γ c₀ a n u₀ t ∈ Set.Ioo 0 (critSonicSpeed γ c₀) := by
  intro t ht
  have hm := bgFlux_bounds hγ hc₀ hn hu₀ hnc ht
  rw [bgSubsonicVel_def]
  exact subsonicRoot_mem hγ hc₀ hm.1 hm.2

/-- The background subsonic exit speed lies in `(0, c_*)`. -/
theorem bgExitSpeed_mem {γ c₀ a b u₀ : ℝ} {n : ℝ → ℝ}
    (hγ : 1 < γ) (hc₀ : 0 < c₀) (hn : IsValidNozzleMetric a b n)
    (hu₀ : u₀ ∈ Set.Ioo (critSonicSpeed γ c₀) (maxSpeed γ c₀))
    (hnc : NonChokingCondition γ c₀ a b n u₀) :
    bgExitSpeed γ c₀ a b n u₀ ∈ Set.Ioo 0 (critSonicSpeed γ c₀) := by
  rw [bgExitSpeed_def]
  exact bgSubsonicVel_mem hγ hc₀ hn hu₀ hnc b ⟨(metric_lt hn).le, le_rfl⟩

/-- At the nozzle entry `a`, the background supersonic velocity equals `u₀`. -/
theorem bgSupersonicVel_at_entry {γ c₀ a b u₀ : ℝ} {n : ℝ → ℝ}
    (hγ : 1 < γ) (hc₀ : 0 < c₀) (hn : IsValidNozzleMetric a b n)
    (hu₀ : u₀ ∈ Set.Ioo (critSonicSpeed γ c₀) (maxSpeed γ c₀))
    (hnc : NonChokingCondition γ c₀ a b n u₀) :
    bgSupersonicVel γ c₀ a n u₀ a = u₀ := by
  have ha_mem : a ∈ Set.Icc a b := ⟨le_rfl, (metric_lt hn).le⟩
  have hna : n a ≠ 0 := (metric_pos hn a ha_mem).ne'
  have hm := bgFlux_bounds hγ hc₀ hn hu₀ hnc ha_mem
  rw [bgSupersonicVel_def]
  have hcancel : massFlux γ c₀ u₀ * n a / n a = massFlux γ c₀ u₀ := mul_div_cancel_right₀ _ hna
  rw [hcancel] at hm ⊢
  exact (supersonicRoot_unique hγ hc₀ hm.1 hm.2 hu₀ rfl).symm

/-- Cross-sectional mass flux conservation along the background supersonic velocity branch. -/
theorem massFlux_bgSupersonicVel {γ c₀ a b u₀ : ℝ} {n : ℝ → ℝ}
    (hγ : 1 < γ) (hc₀ : 0 < c₀) (hn : IsValidNozzleMetric a b n)
    (hu₀ : u₀ ∈ Set.Ioo (critSonicSpeed γ c₀) (maxSpeed γ c₀))
    (hnc : NonChokingCondition γ c₀ a b n u₀) :
    ∀ t ∈ Set.Icc a b,
      massFlux γ c₀ (bgSupersonicVel γ c₀ a n u₀ t) * n t = massFlux γ c₀ u₀ * n a := by
  intro t ht
  have hm := bgFlux_bounds hγ hc₀ hn hu₀ hnc ht
  rw [bgSupersonicVel_def, massFlux_supersonicRoot hγ hc₀ hm.1 hm.2,
    div_mul_cancel₀ _ (metric_pos hn t ht).ne']

/-- Cross-sectional mass flux conservation along the background subsonic velocity branch. -/
theorem massFlux_bgSubsonicVel {γ c₀ a b u₀ : ℝ} {n : ℝ → ℝ}
    (hγ : 1 < γ) (hc₀ : 0 < c₀) (hn : IsValidNozzleMetric a b n)
    (hu₀ : u₀ ∈ Set.Ioo (critSonicSpeed γ c₀) (maxSpeed γ c₀))
    (hnc : NonChokingCondition γ c₀ a b n u₀) :
    ∀ t ∈ Set.Icc a b,
      massFlux γ c₀ (bgSubsonicVel γ c₀ a n u₀ t) * n t = massFlux γ c₀ u₀ * n a := by
  intro t ht
  have hm := bgFlux_bounds hγ hc₀ hn hu₀ hnc ht
  rw [bgSubsonicVel_def, massFlux_subsonicRoot hγ hc₀ hm.1 hm.2,
    div_mul_cancel₀ _ (metric_pos hn t ht).ne']

/-- The Rankine-Hugoniot jump maps the background supersonic velocity to the subsonic velocity. -/
theorem rhJump_bgSupersonicVel {γ c₀ a b u₀ : ℝ} {n : ℝ → ℝ}
    (hγ : 1 < γ) (hc₀ : 0 < c₀) (hn : IsValidNozzleMetric a b n)
    (hu₀ : u₀ ∈ Set.Ioo (critSonicSpeed γ c₀) (maxSpeed γ c₀))
    (hnc : NonChokingCondition γ c₀ a b n u₀) :
    ∀ t ∈ Set.Icc a b,
      rhJump γ c₀ (bgSupersonicVel γ c₀ a n u₀ t) = bgSubsonicVel γ c₀ a n u₀ t := by
  intro t ht
  have hm := bgFlux_bounds hγ hc₀ hn hu₀ hnc ht
  rw [rhJump_def, bgSupersonicVel_def, bgSubsonicVel_def,
    massFlux_supersonicRoot hγ hc₀ hm.1 hm.2]

private lemma bgFlux_hasDerivAt {γ c₀ a b u₀ t : ℝ} {n : ℝ → ℝ}
    (hn : IsValidNozzleMetric a b n) (ht : t ∈ Set.Icc a b) :
    HasDerivAt (fun s => massFlux γ c₀ u₀ * n a / n s)
      (-(massFlux γ c₀ u₀ * n a) * deriv n t / (n t) ^ 2) t := by
  have hdiff : DifferentiableAt ℝ n t := (metric_cd hn t ht).differentiableAt (by norm_num)
  have hdiv :=
    (hasDerivAt_const t (massFlux γ c₀ u₀ * n a)).div hdiff.hasDerivAt (metric_pos hn t ht).ne'
  convert hdiv using 1
  ring

private lemma bgVel_deriv_simplify {γ c₀ u c nt nd : ℝ}
    (hρ : density γ c₀ (u ^ 2) ≠ 0) (hc2 : sonicSpeedSq γ c₀ (u ^ 2) ≠ 0)
    (hdiff : u ^ 2 - sonicSpeedSq γ c₀ (u ^ 2) ≠ 0) (hnt : nt ≠ 0)
    (hflux : density γ c₀ (u ^ 2) * u * nt = c) :
    1 / (density γ c₀ (u ^ 2) * (1 - u ^ 2 / sonicSpeedSq γ c₀ (u ^ 2))) *
        (-c * nd / nt ^ 2) =
      (nd / nt) * (sonicSpeedSq γ c₀ (u ^ 2) * u / (u ^ 2 - sonicSpeedSq γ c₀ (u ^ 2))) := by
  have h1 : 1 - u ^ 2 / sonicSpeedSq γ c₀ (u ^ 2) =
      -(u ^ 2 - sonicSpeedSq γ c₀ (u ^ 2)) / sonicSpeedSq γ c₀ (u ^ 2) := by
    field_simp
    ring
  rw [← hflux, h1]
  field_simp

/-- The background supersonic velocity satisfies the 1D potential flow ODE on `[a, b]`. -/
theorem hasDerivAt_bgSupersonicVel {γ c₀ a b u₀ : ℝ} {n : ℝ → ℝ}
    (hγ : 1 < γ) (hc₀ : 0 < c₀) (hn : IsValidNozzleMetric a b n)
    (hu₀ : u₀ ∈ Set.Ioo (critSonicSpeed γ c₀) (maxSpeed γ c₀))
    (hnc : NonChokingCondition γ c₀ a b n u₀) :
    ∀ t ∈ Set.Icc a b,
      HasDerivAt (bgSupersonicVel γ c₀ a n u₀)
        ((deriv n t / n t) *
          (sonicSpeedSq γ c₀ (bgSupersonicVel γ c₀ a n u₀ t ^ 2) *
            bgSupersonicVel γ c₀ a n u₀ t /
            (bgSupersonicVel γ c₀ a n u₀ t ^ 2 -
              sonicSpeedSq γ c₀ (bgSupersonicVel γ c₀ a n u₀ t ^ 2)))) t := by
  intro t ht
  set u := bgSupersonicVel γ c₀ a n u₀ t
  have hm := bgFlux_bounds hγ hc₀ hn hu₀ hnc ht
  have hu := bgSupersonicVel_mem hγ hc₀ hn hu₀ hnc t ht
  have hsq_max : u ^ 2 < maxSpeed γ c₀ ^ 2 := by
    nlinarith [(critSonicSpeed_pos hγ hc₀).trans hu.1, hu.2]
  have hc2_lt : sonicSpeedSq γ c₀ (u ^ 2) < u ^ 2 :=
    (sonicSpeedSq_lt_iff_gt_crit hγ).mpr (by nlinarith [critSonicSpeed_pos hγ hc₀, hu.1])
  have hfun : bgSupersonicVel γ c₀ a n u₀ =
      supersonicRoot γ c₀ ∘ fun s => massFlux γ c₀ u₀ * n a / n s :=
    funext fun s => by rw [Function.comp_apply, bgSupersonicVel_def]
  rw [hfun]
  have hcomp := (hasDerivAt_supersonicRoot hγ hc₀ hm.1 hm.2).comp t (bgFlux_hasDerivAt hn ht)
  convert hcomp using 1
  have hflux : density γ c₀ (u ^ 2) * u * n t = massFlux γ c₀ u₀ * n a := by
    simpa [massFlux_def] using massFlux_bgSupersonicVel hγ hc₀ hn hu₀ hnc t ht
  exact (bgVel_deriv_simplify (density_pos hγ hsq_max).ne'
    (sonicSpeedSq_pos_of_lt_maxSpeed hγ hsq_max).ne' (by linarith)
    (metric_pos hn t ht).ne' hflux).symm

/-- The background subsonic velocity satisfies the 1D potential flow ODE on `[a, b]`. -/
theorem hasDerivAt_bgSubsonicVel {γ c₀ a b u₀ : ℝ} {n : ℝ → ℝ}
    (hγ : 1 < γ) (hc₀ : 0 < c₀) (hn : IsValidNozzleMetric a b n)
    (hu₀ : u₀ ∈ Set.Ioo (critSonicSpeed γ c₀) (maxSpeed γ c₀))
    (hnc : NonChokingCondition γ c₀ a b n u₀) :
    ∀ t ∈ Set.Icc a b,
      HasDerivAt (bgSubsonicVel γ c₀ a n u₀)
        ((deriv n t / n t) *
          (sonicSpeedSq γ c₀ (bgSubsonicVel γ c₀ a n u₀ t ^ 2) *
            bgSubsonicVel γ c₀ a n u₀ t /
            (bgSubsonicVel γ c₀ a n u₀ t ^ 2 -
              sonicSpeedSq γ c₀ (bgSubsonicVel γ c₀ a n u₀ t ^ 2)))) t := by
  intro t ht
  set u := bgSubsonicVel γ c₀ a n u₀ t
  have hm := bgFlux_bounds hγ hc₀ hn hu₀ hnc ht
  have hu := bgSubsonicVel_mem hγ hc₀ hn hu₀ hnc t ht
  have hsq_crit : u ^ 2 < critSonicSpeed γ c₀ ^ 2 := by nlinarith [hu.1, hu.2]
  have hsq_max : u ^ 2 < maxSpeed γ c₀ ^ 2 := by
    have : critSonicSpeed γ c₀ ^ 2 < maxSpeed γ c₀ ^ 2 := by
      nlinarith [critSonicSpeed_pos hγ hc₀, critSonicSpeed_lt_maxSpeed hγ hc₀]
    linarith
  have hu_lt_c2 : u ^ 2 < sonicSpeedSq γ c₀ (u ^ 2) :=
    (sonicSpeedSq_gt_iff_lt_crit hγ).mpr hsq_crit
  have hfun : bgSubsonicVel γ c₀ a n u₀ =
      subsonicRoot γ c₀ ∘ fun s => massFlux γ c₀ u₀ * n a / n s :=
    funext fun s => by rw [Function.comp_apply, bgSubsonicVel_def]
  rw [hfun]
  have hcomp := (hasDerivAt_subsonicRoot hγ hc₀ hm.1 hm.2).comp t (bgFlux_hasDerivAt hn ht)
  convert hcomp using 1
  have hflux : density γ c₀ (u ^ 2) * u * n t = massFlux γ c₀ u₀ * n a := by
    simpa [massFlux_def] using massFlux_bgSubsonicVel hγ hc₀ hn hu₀ hnc t ht
  exact (bgVel_deriv_simplify (density_pos hγ hsq_max).ne'
    (sonicSpeedSq_pos_of_lt_maxSpeed hγ hsq_max).ne' (by linarith)
    (metric_pos hn t ht).ne' hflux).symm

/-- The background supersonic velocity is `C²` at every point of `[a, b]`. -/
theorem contDiffAt_bgSupersonicVel {γ c₀ a b u₀ : ℝ} {n : ℝ → ℝ}
    (hγ : 1 < γ) (hc₀ : 0 < c₀) (hn : IsValidNozzleMetric a b n)
    (hu₀ : u₀ ∈ Set.Ioo (critSonicSpeed γ c₀) (maxSpeed γ c₀))
    (hnc : NonChokingCondition γ c₀ a b n u₀) :
    ∀ t ∈ Set.Icc a b, ContDiffAt ℝ 2 (bgSupersonicVel γ c₀ a n u₀) t := by
  intro t ht
  have hm := bgFlux_bounds hγ hc₀ hn hu₀ hnc ht
  have hm_cd : ContDiffAt ℝ 2 (fun s => massFlux γ c₀ u₀ * n a / n s) t :=
    contDiffAt_const.div (metric_cd hn t ht) (metric_pos hn t ht).ne'
  have hfun : bgSupersonicVel γ c₀ a n u₀ =
      supersonicRoot γ c₀ ∘ fun s => massFlux γ c₀ u₀ * n a / n s :=
    funext fun s => by rw [Function.comp_apply, bgSupersonicVel_def]
  rw [hfun]
  exact (contDiffAt_supersonicRoot hγ hc₀ hm.1 hm.2).comp t hm_cd

/-- The background subsonic velocity is `C²` at every point of `[a, b]`. -/
theorem contDiffAt_bgSubsonicVel {γ c₀ a b u₀ : ℝ} {n : ℝ → ℝ}
    (hγ : 1 < γ) (hc₀ : 0 < c₀) (hn : IsValidNozzleMetric a b n)
    (hu₀ : u₀ ∈ Set.Ioo (critSonicSpeed γ c₀) (maxSpeed γ c₀))
    (hnc : NonChokingCondition γ c₀ a b n u₀) :
    ∀ t ∈ Set.Icc a b, ContDiffAt ℝ 2 (bgSubsonicVel γ c₀ a n u₀) t := by
  intro t ht
  have hm := bgFlux_bounds hγ hc₀ hn hu₀ hnc ht
  have hm_cd : ContDiffAt ℝ 2 (fun s => massFlux γ c₀ u₀ * n a / n s) t :=
    contDiffAt_const.div (metric_cd hn t ht) (metric_pos hn t ht).ne'
  have hfun : bgSubsonicVel γ c₀ a n u₀ =
      subsonicRoot γ c₀ ∘ fun s => massFlux γ c₀ u₀ * n a / n s :=
    funext fun s => by rw [Function.comp_apply, bgSubsonicVel_def]
  rw [hfun]
  exact (contDiffAt_subsonicRoot hγ hc₀ hm.1 hm.2).comp t hm_cd

/-! ### Antiderivative regularity, potential derivatives, and PDE satisfaction -/

private lemma exists_open_interval_contDiffAt_two {a b : ℝ} {f : ℝ → ℝ}
    (hab : a < b) (hf : ∀ t ∈ Set.Icc a b, ContDiffAt ℝ 2 f t) :
    ∃ δ > 0, ∀ s ∈ Set.Ioo (a - δ) (b + δ), ContDiffAt ℝ 2 f s := by
  have hva : ∀ᶠ s in 𝓝 a, ContDiffAt ℝ 2 f s :=
    (hf a ⟨le_rfl, hab.le⟩).eventually (by norm_num)
  have hvb : ∀ᶠ s in 𝓝 b, ContDiffAt ℝ 2 f s :=
    (hf b ⟨hab.le, le_rfl⟩).eventually (by norm_num)
  rw [Metric.eventually_nhds_iff] at hva hvb
  rcases hva with ⟨δa, hδa, hfa⟩
  rcases hvb with ⟨δb, hδb, hfb⟩
  refine ⟨min δa δb, lt_min hδa hδb, fun s hs => ?_⟩
  by_cases hsa : s < a
  · apply hfa
    rw [Real.dist_eq, abs_of_neg (by linarith)]
    linarith [hs.1, min_le_left δa δb]
  · by_cases hsb : s ≤ b
    · exact hf s ⟨not_lt.mp hsa, hsb⟩
    · apply hfb
      rw [Real.dist_eq, abs_of_pos (by linarith)]
      linarith [hs.2, min_le_right δa δb]

private lemma uIcc_subset_open_ext {a b δ x₀ s : ℝ}
    (hδ : 0 < δ) (hx₀ : x₀ ∈ Set.Icc a b) (hs : s ∈ Set.Ioo (a - δ) (b + δ)) :
    Set.uIcc x₀ s ⊆ Set.Ioo (a - δ) (b + δ) := by
  intro r hr
  refine ⟨lt_of_lt_of_le (lt_min (by linarith [hx₀.1]) hs.1) hr.1,
    lt_of_le_of_lt hr.2 (max_lt (by linarith [hx₀.2]) hs.2)⟩

private lemma intervalIntegral_hasDerivAt_open {a b x₀ : ℝ} {f : ℝ → ℝ}
    (hab : a < b) (hx₀ : x₀ ∈ Set.Icc a b) (hf : ∀ t ∈ Set.Icc a b, ContDiffAt ℝ 2 f t) :
    ∃ δ > 0, ∀ s ∈ Set.Ioo (a - δ) (b + δ),
      HasDerivAt (fun r => ∫ w in x₀..r, f w) (f s) s := by
  rcases exists_open_interval_contDiffAt_two hab hf with ⟨δ, hδ, hf_ext⟩
  have hcont : ContinuousOn f (Set.Ioo (a - δ) (b + δ)) :=
    fun s hs => (hf_ext s hs).continuousAt.continuousWithinAt
  refine ⟨δ, hδ, fun s hs => ?_⟩
  have hint : IntervalIntegrable f volume x₀ s :=
    (hcont.mono (uIcc_subset_open_ext hδ hx₀ hs)).intervalIntegrable
  have hmeas : StronglyMeasurableAtFilter f (𝓝 s) volume :=
    hcont.stronglyMeasurableAtFilter isOpen_Ioo s hs
  exact intervalIntegral.integral_hasDerivAt_right hint hmeas (hf_ext s hs).continuousAt

private lemma intervalIntegral_contDiffAt_two_on_Icc {a b x₀ : ℝ} {f : ℝ → ℝ}
    (hab : a < b) (hx₀ : x₀ ∈ Set.Icc a b) (hf : ∀ t ∈ Set.Icc a b, ContDiffAt ℝ 2 f t) :
    ∀ t ∈ Set.Icc a b, ContDiffAt ℝ 2 (fun s => ∫ r in x₀..s, f r) t := by
  rcases intervalIntegral_hasDerivAt_open hab hx₀ hf with ⟨δ, hδ, hderiv⟩
  intro t ht
  have ht_mem : t ∈ Set.Ioo (a - δ) (b + δ) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  rw [show (2 : WithTop ℕ∞) = ((1 : ℕ) : WithTop ℕ∞) + 1 by rfl, contDiffAt_succ_iff_hasFDerivAt]
  refine ⟨fun s => ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (f s),
    ⟨Set.Ioo (a - δ) (b + δ), isOpen_Ioo.mem_nhds ht_mem, fun s hs => (hderiv s hs).hasFDerivAt⟩,
    ?_⟩
  have hlin : ContDiffAt ℝ 1
      (ContinuousLinearMap.smulRightL ℝ ℝ ℝ (1 : ℝ →L[ℝ] ℝ)) (f t) :=
    (ContinuousLinearMap.smulRightL ℝ ℝ ℝ (1 : ℝ →L[ℝ] ℝ)).contDiff.contDiffAt
  exact hlin.comp t ((hf t ht).of_le (by norm_num))

/-- The derivative of `bgSupersonicPot` on `[a, b]` is `bgSupersonicVel`. -/
theorem hasDerivAt_bgSupersonicPot {γ c₀ a b u₀ : ℝ} {n : ℝ → ℝ}
    (hγ : 1 < γ) (hc₀ : 0 < c₀) (hn : IsValidNozzleMetric a b n)
    (hu₀ : u₀ ∈ Set.Ioo (critSonicSpeed γ c₀) (maxSpeed γ c₀))
    (hnc : NonChokingCondition γ c₀ a b n u₀) :
    ∀ t ∈ Set.Icc a b,
      HasDerivAt (bgSupersonicPot γ c₀ a n u₀) (bgSupersonicVel γ c₀ a n u₀ t) t := by
  have hfun : bgSupersonicPot γ c₀ a n u₀ = fun t => ∫ s in a..t, bgSupersonicVel γ c₀ a n u₀ s :=
    funext fun t => bgSupersonicPot_def γ c₀ a n u₀ t
  rw [hfun]
  rcases intervalIntegral_hasDerivAt_open (metric_lt hn) ⟨le_rfl, (metric_lt hn).le⟩
    (contDiffAt_bgSupersonicVel hγ hc₀ hn hu₀ hnc) with ⟨δ, hδ, hderiv⟩
  exact fun t ht => hderiv t ⟨by linarith [ht.1], by linarith [ht.2]⟩

/-- The derivative of `bgSubsonicPot` on `[a, b]` is `bgSubsonicVel`. -/
theorem hasDerivAt_bgSubsonicPot {γ c₀ a b u₀ x_b : ℝ} {n : ℝ → ℝ}
    (hγ : 1 < γ) (hc₀ : 0 < c₀) (hn : IsValidNozzleMetric a b n)
    (hu₀ : u₀ ∈ Set.Ioo (critSonicSpeed γ c₀) (maxSpeed γ c₀))
    (hnc : NonChokingCondition γ c₀ a b n u₀) (hx_b : x_b ∈ Set.Icc a b) :
    ∀ t ∈ Set.Icc a b,
      HasDerivAt (bgSubsonicPot γ c₀ a n u₀ x_b) (bgSubsonicVel γ c₀ a n u₀ t) t := by
  have hfun : bgSubsonicPot γ c₀ a n u₀ x_b =
      fun s => bgSupersonicPot γ c₀ a n u₀ x_b + ∫ r in x_b..s, bgSubsonicVel γ c₀ a n u₀ r :=
    funext fun s => bgSubsonicPot_def γ c₀ a n u₀ x_b s
  rw [hfun]
  rcases intervalIntegral_hasDerivAt_open (metric_lt hn) hx_b
    (contDiffAt_bgSubsonicVel hγ hc₀ hn hu₀ hnc) with ⟨δ, hδ, hderiv⟩
  intro t ht
  simpa using (hderiv t ⟨by linarith [ht.1], by linarith [ht.2]⟩).const_add
    (bgSupersonicPot γ c₀ a n u₀ x_b)

/-- The upstream background potential `bgSupersonicPot` is `C²` at every point of `[a, b]`. -/
theorem contDiffAt_bgSupersonicPot {γ c₀ a b u₀ : ℝ} {n : ℝ → ℝ}
    (hγ : 1 < γ) (hc₀ : 0 < c₀) (hn : IsValidNozzleMetric a b n)
    (hu₀ : u₀ ∈ Set.Ioo (critSonicSpeed γ c₀) (maxSpeed γ c₀))
    (hnc : NonChokingCondition γ c₀ a b n u₀) :
    ∀ t ∈ Set.Icc a b, ContDiffAt ℝ 2 (bgSupersonicPot γ c₀ a n u₀) t := by
  have hfun : bgSupersonicPot γ c₀ a n u₀ = fun t => ∫ s in a..t, bgSupersonicVel γ c₀ a n u₀ s :=
    funext fun t => bgSupersonicPot_def γ c₀ a n u₀ t
  rw [hfun]
  exact intervalIntegral_contDiffAt_two_on_Icc (metric_lt hn) ⟨le_rfl, (metric_lt hn).le⟩
    (contDiffAt_bgSupersonicVel hγ hc₀ hn hu₀ hnc)

/-- The downstream background potential `bgSubsonicPot` is `C²` at every point of `[a, b]`. -/
theorem contDiffAt_bgSubsonicPot {γ c₀ a b u₀ x_b : ℝ} {n : ℝ → ℝ}
    (hγ : 1 < γ) (hc₀ : 0 < c₀) (hn : IsValidNozzleMetric a b n)
    (hu₀ : u₀ ∈ Set.Ioo (critSonicSpeed γ c₀) (maxSpeed γ c₀))
    (hnc : NonChokingCondition γ c₀ a b n u₀) (hx_b : x_b ∈ Set.Icc a b) :
    ∀ t ∈ Set.Icc a b, ContDiffAt ℝ 2 (bgSubsonicPot γ c₀ a n u₀ x_b) t := by
  intro t ht
  have hfun : bgSubsonicPot γ c₀ a n u₀ x_b =
      fun s => bgSupersonicPot γ c₀ a n u₀ x_b + ∫ r in x_b..s, bgSubsonicVel γ c₀ a n u₀ r :=
    funext fun s => bgSubsonicPot_def γ c₀ a n u₀ x_b s
  rw [hfun]
  exact contDiffAt_const.add
    (intervalIntegral_contDiffAt_two_on_Icc (metric_lt hn) hx_b
      (contDiffAt_bgSubsonicVel hγ hc₀ hn hu₀ hnc) t ht)

private lemma potentialFlowOp_of_1d_ode {γ c₀ a b : ℝ} {n F u : ℝ → ℝ} {x : E2}
    (hn : IsValidNozzleMetric a b n) (hx : x ∈ nozzleStrip a b)
    (hF_cd : ContDiffAt ℝ 2 F (x 0))
    (hF_deriv_ev : ∀ᶠ s in 𝓝 (x 0), HasDerivAt F (u s) s)
    (hu_ode : HasDerivAt u
      ((deriv n (x 0) / n (x 0)) *
        (sonicSpeedSq γ c₀ (u (x 0) ^ 2) * u (x 0) /
          (u (x 0) ^ 2 - sonicSpeedSq γ c₀ (u (x 0) ^ 2)))) (x 0))
    (hne : u (x 0) ^ 2 - sonicSpeedSq γ c₀ (u (x 0) ^ 2) ≠ 0) :
    potentialFlowOp γ c₀ n (fun z : E2 => F (z 0)) x = 0 := by
  have ht : x 0 ∈ Set.Icc a b := mem_nozzleStrip.mp hx
  have hnt : n (x 0) ≠ 0 := (metric_pos hn (x 0) ht).ne'
  have hF_cd1 : ContDiffAt ℝ 1 F (x 0) := hF_cd.of_le (by norm_num)
  have hderiv_ev : deriv F =ᶠ[𝓝 (x 0)] u := hF_deriv_ev.mono fun s hs => hs.deriv
  have hp1 : partial1 (fun z : E2 => F (z 0)) x = u (x 0) := by
    rw [partial1_of_comp_fst hF_cd1, hderiv_ev.eq_of_nhds]
  have hp2 : partial2 (fun z : E2 => F (z 0)) x = 0 := partial2_of_comp_fst hF_cd1
  have hp11 : partial11 (fun z : E2 => F (z 0)) x =
      (deriv n (x 0) / n (x 0)) *
        (sonicSpeedSq γ c₀ (u (x 0) ^ 2) * u (x 0) /
          (u (x 0) ^ 2 - sonicSpeedSq γ c₀ (u (x 0) ^ 2))) := by
    rw [partial11_of_comp_fst hF_cd, hderiv_ev.deriv_eq, hu_ode.deriv]
  have hp12 : partial12 (fun z : E2 => F (z 0)) x = 0 := partial12_of_comp_fst hF_cd
  have hp22 : partial22 (fun z : E2 => F (z 0)) x = 0 := partial22_of_comp_fst hF_cd
  have hgrad : metricGradSq n (fun z : E2 => F (z 0)) x = u (x 0) ^ 2 := by
    rw [metricGradSq_def, hp1, hp2]
    ring
  rw [potentialFlowOp_def, hgrad, hp1, hp2, hp11, hp12, hp22]
  field_simp
  ring

/-- The upstream background potential satisfies the steady potential flow PDE on `[a, b] × ℝ`. -/
theorem potentialFlowOp_bgSupersonicPot {γ c₀ a b u₀ : ℝ} {n : ℝ → ℝ}
    (hγ : 1 < γ) (hc₀ : 0 < c₀) (hn : IsValidNozzleMetric a b n)
    (hu₀ : u₀ ∈ Set.Ioo (critSonicSpeed γ c₀) (maxSpeed γ c₀))
    (hnc : NonChokingCondition γ c₀ a b n u₀) :
    ∀ x ∈ nozzleStrip a b,
      potentialFlowOp γ c₀ n (fun z => bgSupersonicPot γ c₀ a n u₀ (z 0)) x = 0 := by
  intro x hx
  have ht : x 0 ∈ Set.Icc a b := mem_nozzleStrip.mp hx
  have hu := bgSupersonicVel_mem hγ hc₀ hn hu₀ hnc (x 0) ht
  have hc2_lt : sonicSpeedSq γ c₀ (bgSupersonicVel γ c₀ a n u₀ (x 0) ^ 2) <
      bgSupersonicVel γ c₀ a n u₀ (x 0) ^ 2 :=
    (sonicSpeedSq_lt_iff_gt_crit hγ).mpr (by nlinarith [critSonicSpeed_pos hγ hc₀, hu.1])
  rcases intervalIntegral_hasDerivAt_open (metric_lt hn) ⟨le_rfl, (metric_lt hn).le⟩
    (contDiffAt_bgSupersonicVel hγ hc₀ hn hu₀ hnc) with ⟨δ, hδ, hderiv⟩
  have hev : ∀ᶠ s in 𝓝 (x 0),
      HasDerivAt (bgSupersonicPot γ c₀ a n u₀) (bgSupersonicVel γ c₀ a n u₀ s) s := by
    have hfun : bgSupersonicPot γ c₀ a n u₀ =
        fun r => ∫ w in a..r, bgSupersonicVel γ c₀ a n u₀ w :=
      funext fun r => bgSupersonicPot_def γ c₀ a n u₀ r
    rw [hfun]
    filter_upwards [isOpen_Ioo.mem_nhds
      (show x 0 ∈ Set.Ioo (a - δ) (b + δ) from ⟨by linarith [ht.1], by linarith [ht.2]⟩)]
      with s hs
    exact hderiv s hs
  exact potentialFlowOp_of_1d_ode hn hx
    (contDiffAt_bgSupersonicPot hγ hc₀ hn hu₀ hnc (x 0) ht)
    hev (hasDerivAt_bgSupersonicVel hγ hc₀ hn hu₀ hnc (x 0) ht) (by linarith)

/-- The downstream background potential satisfies the steady potential flow PDE on `[a, b] × ℝ`. -/
theorem potentialFlowOp_bgSubsonicPot {γ c₀ a b u₀ : ℝ} {n : ℝ → ℝ}
    (hγ : 1 < γ) (hc₀ : 0 < c₀) (hn : IsValidNozzleMetric a b n)
    (hu₀ : u₀ ∈ Set.Ioo (critSonicSpeed γ c₀) (maxSpeed γ c₀))
    (hnc : NonChokingCondition γ c₀ a b n u₀) :
    ∀ x_b ∈ Set.Icc a b, ∀ x ∈ nozzleStrip a b,
      potentialFlowOp γ c₀ n (fun z => bgSubsonicPot γ c₀ a n u₀ x_b (z 0)) x = 0 := by
  intro x_b hx_b x hx
  have ht : x 0 ∈ Set.Icc a b := mem_nozzleStrip.mp hx
  have hu := bgSubsonicVel_mem hγ hc₀ hn hu₀ hnc (x 0) ht
  have hu_lt_c2 : bgSubsonicVel γ c₀ a n u₀ (x 0) ^ 2 <
      sonicSpeedSq γ c₀ (bgSubsonicVel γ c₀ a n u₀ (x 0) ^ 2) :=
    (sonicSpeedSq_gt_iff_lt_crit hγ).mpr (by nlinarith [hu.1, hu.2])
  rcases intervalIntegral_hasDerivAt_open (metric_lt hn) hx_b
    (contDiffAt_bgSubsonicVel hγ hc₀ hn hu₀ hnc) with ⟨δ, hδ, hderiv⟩
  have hev : ∀ᶠ s in 𝓝 (x 0),
      HasDerivAt (bgSubsonicPot γ c₀ a n u₀ x_b) (bgSubsonicVel γ c₀ a n u₀ s) s := by
    have hfun : bgSubsonicPot γ c₀ a n u₀ x_b =
        fun r => bgSupersonicPot γ c₀ a n u₀ x_b + ∫ w in x_b..r, bgSubsonicVel γ c₀ a n u₀ w :=
      funext fun r => bgSubsonicPot_def γ c₀ a n u₀ x_b r
    rw [hfun]
    filter_upwards [isOpen_Ioo.mem_nhds
      (show x 0 ∈ Set.Ioo (a - δ) (b + δ) from ⟨by linarith [ht.1], by linarith [ht.2]⟩)]
      with s hs
    simpa using (hderiv s hs).const_add (bgSupersonicPot γ c₀ a n u₀ x_b)
  exact potentialFlowOp_of_1d_ode hn hx
    (contDiffAt_bgSubsonicPot hγ hc₀ hn hu₀ hnc hx_b (x 0) ht)
    hev (hasDerivAt_bgSubsonicVel hγ hc₀ hn hu₀ hnc (x 0) ht) (by linarith)

/-! ### Existence of background transonic shock solutions (general manifold and `S²`) -/

private lemma continuousAt_piecewise_le {f g : ℝ → ℝ} {x_b t : ℝ}
    (hf : ContinuousAt f t) (hg : ContinuousAt g t) (heq : f x_b = g x_b) :
    ContinuousAt (fun s => if s ≤ x_b then f s else g s) t := by
  rcases lt_trichotomy t x_b with hlt | rfl | hgt
  · refine hf.congr ?_
    filter_upwards [gt_mem_nhds hlt] with s hs
    simp [le_of_lt hs]
  · rw [Metric.continuousAt_iff] at hf hg ⊢
    intro ε hε
    rcases hf ε hε with ⟨δ₁, hδ₁, h1⟩
    rcases hg ε hε with ⟨δ₂, hδ₂, h2⟩
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun s hs => ?_⟩
    simp only [le_refl, ↓reduceIte]
    split_ifs with hle
    · exact h1 (lt_of_lt_of_le hs (min_le_left _ _))
    · rw [heq]
      exact h2 (lt_of_lt_of_le hs (min_le_right _ _))
  · refine hg.congr ?_
    filter_upwards [lt_mem_nhds hgt] with s hs
    simp [not_le_of_gt hs]

private lemma bgPot_partials_1d {f : ℝ → ℝ} {n : ℝ → ℝ} {u : ℝ} {x : E2}
    (hf : ContDiffAt ℝ 2 f (x 0)) (hd : HasDerivAt f u (x 0)) :
    partial1 (fun z => f (z 0)) x = u ∧
    partial2 (fun z => f (z 0)) x = 0 ∧
    metricGradSq n (fun z => f (z 0)) x = u ^ 2 := by
  have hcd1 : ContDiffAt ℝ 1 f (x 0) := hf.of_le (by norm_num)
  have hp1 : partial1 (fun z => f (z 0)) x = u := by
    rw [partial1_of_comp_fst hcd1, hd.deriv]
  have hp2 : partial2 (fun z => f (z 0)) x = 0 := partial2_of_comp_fst hcd1
  refine ⟨hp1, hp2, ?_⟩
  rw [metricGradSq_def, hp1, hp2]
  ring

/-- Existence of a symmetric background transonic shock solution with flat shock at any
`x_b ∈ (a, b)` on a general axisymmetric nozzle satisfying the non-choking condition. -/
theorem exists_background_transonic_shock {γ c₀ a b u₀ x_b : ℝ} {n : ℝ → ℝ}
    (hγ : 1 < γ) (hc₀ : 0 < c₀) (hn : IsValidNozzleMetric a b n)
    (hu₀ : u₀ ∈ Set.Ioo (critSonicSpeed γ c₀) (maxSpeed γ c₀))
    (hnc : NonChokingCondition γ c₀ a b n u₀) (hx_b : x_b ∈ Set.Ioo a b) :
    IsBackgroundTransonicShockSolution γ c₀ a b n u₀ (bgExitSpeed γ c₀ a b n u₀) x_b
      (bgPotential γ c₀ a n u₀ x_b) := by
  have hx_b_icc : x_b ∈ Set.Icc a b := ⟨hx_b.1.le, hx_b.2.le⟩
  have ha_icc : a ∈ Set.Icc a b := ⟨le_rfl, (metric_lt hn).le⟩
  have hb_icc : b ∈ Set.Icc a b := ⟨(metric_lt hn).le, le_rfl⟩
  rw [isBackgroundTransonicShockSolution_iff, isTransonicShockSolution_iff]
  refine ⟨hx_b.1, hx_b.2, fun _ => rfl, contDiff_const, fun _ => hx_b, ?_, ?_, ?_⟩
  · rw [periodic2_def]
    intro x
    simp
  · have hcont1d : ContinuousOn (bgPotential γ c₀ a n u₀ x_b) (Set.Icc a b) := by
      intro t ht
      have hfun : bgPotential γ c₀ a n u₀ x_b =
          fun s => if s ≤ x_b then bgSupersonicPot γ c₀ a n u₀ s
            else bgSubsonicPot γ c₀ a n u₀ x_b s :=
        funext fun s => bgPotential_def γ c₀ a n u₀ x_b s
      rw [hfun]
      have hf : ContinuousAt (bgSupersonicPot γ c₀ a n u₀) t :=
        (contDiffAt_bgSupersonicPot hγ hc₀ hn hu₀ hnc t ht).continuousAt
      have hg : ContinuousAt (bgSubsonicPot γ c₀ a n u₀ x_b) t :=
        (contDiffAt_bgSubsonicPot hγ hc₀ hn hu₀ hnc hx_b_icc t ht).continuousAt
      have heq : bgSupersonicPot γ c₀ a n u₀ x_b = bgSubsonicPot γ c₀ a n u₀ x_b x_b := by
        rw [bgSubsonicPot_def, intervalIntegral.integral_same, add_zero]
      exact (continuousAt_piecewise_le hf hg heq).continuousWithinAt
    have hproj : ContinuousOn (fun x : E2 => x 0) (nozzleStrip a b) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.continuousOn
    exact hcont1d.comp hproj fun x hx => mem_nozzleStrip.mp hx
  · refine ⟨fun z => bgSupersonicPot γ c₀ a n u₀ (z 0),
      fun z => bgSubsonicPot γ c₀ a n u₀ x_b (z 0),
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [periodic2_def]
      intro x
      simp
    · rw [periodic2_def]
      intro x
      simp
    · intro x hx
      have hxu := mem_closedUpstream.mp hx
      have ht : x 0 ∈ Set.Icc a b := ⟨hxu.1, hxu.2.trans hx_b.2.le⟩
      exact contDiffAt_of_comp_fst (contDiffAt_bgSupersonicPot hγ hc₀ hn hu₀ hnc (x 0) ht)
    · intro x hx
      have hxd := mem_closedDownstream.mp hx
      have ht : x 0 ∈ Set.Icc a b := ⟨hx_b.1.le.trans hxd.1, hxd.2⟩
      exact contDiffAt_of_comp_fst (contDiffAt_bgSubsonicPot hγ hc₀ hn hu₀ hnc hx_b_icc (x 0) ht)
    · intro x hx
      dsimp only
      rw [bgPotential_def, ite_eq_left_iff.mpr fun h => absurd (mem_closedUpstream.mp hx).2 h]
    · intro x hx
      dsimp only
      rw [bgPotential_def]
      split_ifs with hle
      · have hEq : x 0 = x_b := le_antisymm hle (mem_closedDownstream.mp hx).1
        rw [hEq, bgSubsonicPot_def, intervalIntegral.integral_same, add_zero]
      · rfl
    · intro x hx
      have hxu := mem_closedUpstream.mp hx
      have ht : x 0 ∈ Set.Icc a b := ⟨hxu.1, hxu.2.trans hx_b.2.le⟩
      have hpar := bgPot_partials_1d (n := n)
        (contDiffAt_bgSupersonicPot hγ hc₀ hn hu₀ hnc (x 0) ht)
        (hasDerivAt_bgSupersonicPot hγ hc₀ hn hu₀ hnc (x 0) ht)
      have hu := bgSupersonicVel_mem hγ hc₀ hn hu₀ hnc (x 0) ht
      have hcpos := critSonicSpeed_pos hγ hc₀
      rw [hpar.2.2]
      exact ⟨by nlinarith [hu.1], by nlinarith [hu.1, hu.2]⟩
    · intro x hx
      have hxd := mem_closedDownstream.mp hx
      have ht : x 0 ∈ Set.Icc a b := ⟨hx_b.1.le.trans hxd.1, hxd.2⟩
      have hpar := bgPot_partials_1d (n := n)
        (contDiffAt_bgSubsonicPot hγ hc₀ hn hu₀ hnc hx_b_icc (x 0) ht)
        (hasDerivAt_bgSubsonicPot hγ hc₀ hn hu₀ hnc hx_b_icc (x 0) ht)
      have hu := bgSubsonicVel_mem hγ hc₀ hn hu₀ hnc (x 0) ht
      rw [hpar.2.2]
      nlinarith [hu.1, hu.2]
    · intro x hx
      have hxu := mem_upstreamRegion.mp hx
      exact potentialFlowOp_bgSupersonicPot hγ hc₀ hn hu₀ hnc x
        (mem_nozzleStrip.mpr ⟨hxu.1.le, hxu.2.le.trans hx_b.2.le⟩)
    · intro x hx
      have hxd := mem_downstreamRegion.mp hx
      exact potentialFlowOp_bgSubsonicPot hγ hc₀ hn hu₀ hnc x_b hx_b_icc x
        (mem_nozzleStrip.mpr ⟨hx_b.1.le.trans hxd.1.le, hxd.2.le⟩)
    · intro y
      have hpar := bgPot_partials_1d (n := n) (x := mkE2 a y)
        (by simpa using contDiffAt_bgSupersonicPot hγ hc₀ hn hu₀ hnc a ha_icc)
        (by simpa using hasDerivAt_bgSupersonicPot hγ hc₀ hn hu₀ hnc a ha_icc)
      rw [hpar.1, hpar.2.1, bgSupersonicVel_at_entry hγ hc₀ hn hu₀ hnc]
      exact ⟨rfl, rfl⟩
    · intro y
      have hpar := bgPot_partials_1d (n := n) (x := mkE2 b y)
        (by simpa using contDiffAt_bgSubsonicPot hγ hc₀ hn hu₀ hnc hx_b_icc b hb_icc)
        (by simpa using hasDerivAt_bgSubsonicPot hγ hc₀ hn hu₀ hnc hx_b_icc b hb_icc)
      rw [hpar.2.2, bgExitSpeed_def]
    · intro y
      have hpar := bgPot_partials_1d (n := n) (x := mkE2 a y)
        (by simpa using contDiffAt_bgSupersonicPot hγ hc₀ hn hu₀ hnc a ha_icc)
        (by simpa using hasDerivAt_bgSupersonicPot hγ hc₀ hn hu₀ hnc a ha_icc)
      rw [hpar.1, bgSupersonicVel_at_entry hγ hc₀ hn hu₀ hnc]
      exact ((critSonicSpeed_pos hγ hc₀).trans hu₀.1).le
    · intro y
      have hpar := bgPot_partials_1d (n := n) (x := mkE2 b y)
        (by simpa using contDiffAt_bgSubsonicPot hγ hc₀ hn hu₀ hnc hx_b_icc b hb_icc)
        (by simpa using hasDerivAt_bgSubsonicPot hγ hc₀ hn hu₀ hnc hx_b_icc b hb_icc)
      rw [hpar.1]
      exact (bgSubsonicVel_mem hγ hc₀ hn hu₀ hnc b hb_icc).1.le
    · intro y
      have hparm := bgPot_partials_1d (n := n) (x := mkE2 x_b y)
        (by simpa using contDiffAt_bgSupersonicPot hγ hc₀ hn hu₀ hnc x_b hx_b_icc)
        (by simpa using hasDerivAt_bgSupersonicPot hγ hc₀ hn hu₀ hnc x_b hx_b_icc)
      have hparp := bgPot_partials_1d (n := n) (x := mkE2 x_b y)
        (by simpa using contDiffAt_bgSubsonicPot hγ hc₀ hn hu₀ hnc hx_b_icc x_b hx_b_icc)
        (by simpa using hasDerivAt_bgSubsonicPot hγ hc₀ hn hu₀ hnc hx_b_icc x_b hx_b_icc)
      have hnm : shockNormalDeriv n (fun _ => x_b)
          (fun z => bgSupersonicPot γ c₀ a n u₀ (z 0)) y =
          bgSupersonicVel γ c₀ a n u₀ x_b := by
        rw [shockNormalDeriv_def, hparm.1, hparm.2.1]
        ring
      have hnp : shockNormalDeriv n (fun _ => x_b)
          (fun z => bgSubsonicPot γ c₀ a n u₀ x_b (z 0)) y =
          bgSubsonicVel γ c₀ a n u₀ x_b := by
        rw [shockNormalDeriv_def, hparp.1, hparp.2.1]
        ring
      rw [hparm.2.2, hparp.2.2, hnm, hnp, ← massFlux_def, ← massFlux_def]
      have hm := bgFlux_bounds hγ hc₀ hn hu₀ hnc hx_b_icc
      rw [bgSupersonicVel_def, bgSubsonicVel_def,
        massFlux_supersonicRoot hγ hc₀ hm.1 hm.2, massFlux_subsonicRoot hγ hc₀ hm.1 hm.2]

/-- The warp factor `sin` is a valid axisymmetric nozzle metric on `[θ₀, θ₁] ⊂ (0, π)`. -/
theorem isValidNozzleMetric_sin {θ₀ θ₁ : ℝ}
    (hθ₀ : 0 < θ₀) (hθ : θ₀ < θ₁) (hθ₁ : θ₁ < Real.pi) :
    IsValidNozzleMetric θ₀ θ₁ Real.sin := by
  rw [isValidNozzleMetric_iff]
  refine ⟨hθ, fun t _ => Real.contDiff_sin.contDiffAt, fun t ht => ?_⟩
  exact Real.sin_pos_of_pos_of_lt_pi (hθ₀.trans_le ht.1) (ht.2.trans_lt hθ₁)

/-- Whenever the cross-sectional factor satisfies `n(a) ≤ n(t)` on `[a, b]`, the non-choking
condition holds automatically for every supersonic entry speed `u₀ ∈ (c_*, u_max)`. -/
theorem nonChokingCondition_of_ge_entry {γ c₀ a b u₀ : ℝ} {n : ℝ → ℝ}
    (hγ : 1 < γ) (hc₀ : 0 < c₀) (hn : IsValidNozzleMetric a b n)
    (hu₀ : u₀ ∈ Set.Ioo (critSonicSpeed γ c₀) (maxSpeed γ c₀))
    (hge : ∀ t ∈ Set.Icc a b, n a ≤ n t) :
    NonChokingCondition γ c₀ a b n u₀ := by
  rw [nonChokingCondition_iff]
  intro t ht
  have hna : 0 < n a := metric_pos hn a ⟨le_rfl, (metric_lt hn).le⟩
  have hu₀_pos : 0 < u₀ := (critSonicSpeed_pos hγ hc₀).trans hu₀.1
  have hF_lt : massFlux γ c₀ u₀ < massFlux γ c₀ (critSonicSpeed γ c₀) :=
    massFlux_lt_crit hγ hc₀ hu₀_pos.le hu₀.2.le hu₀.1.ne'
  have hFc_pos : 0 < massFlux γ c₀ (critSonicSpeed γ c₀) := massFlux_crit_pos hγ hc₀
  calc
    massFlux γ c₀ u₀ * n a < massFlux γ c₀ (critSonicSpeed γ c₀) * n a :=
      mul_lt_mul_of_pos_right hF_lt hna
    _ ≤ massFlux γ c₀ (critSonicSpeed γ c₀) * n t :=
      mul_le_mul_of_nonneg_left (hge t ht) hFc_pos.le

/-- On the unit 2-sphere `S²`, the geometric condition `θ₀ + θ₁ ≤ π` implies `sin θ₀ ≤ sin θ`
on `[θ₀, θ₁]` and hence guarantees the non-choking condition for all `u₀ ∈ (c_*, u_max)`. -/
theorem sphereNonChokingCondition_of_sum_le_pi {γ c₀ θ₀ θ₁ u₀ : ℝ}
    (hγ : 1 < γ) (hc₀ : 0 < c₀)
    (hθ₀ : 0 < θ₀) (hθ : θ₀ < θ₁) (hsum : θ₀ + θ₁ ≤ Real.pi)
    (hu₀ : u₀ ∈ Set.Ioo (critSonicSpeed γ c₀) (maxSpeed γ c₀)) :
    SphereNonChokingCondition γ c₀ θ₀ θ₁ u₀ := by
  rw [sphereNonChokingCondition_iff]
  have hθ₁ : θ₁ < Real.pi := by linarith
  refine nonChokingCondition_of_ge_entry hγ hc₀
    (isValidNozzleMetric_sin hθ₀ hθ hθ₁) hu₀ ?_
  intro t ht
  by_cases hhalf : t ≤ Real.pi / 2
  · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hhalf ht.1
  · push Not at hhalf
    rw [← Real.sin_pi_sub t]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith)
      (by linarith [ht.2])

/-- Existence of a symmetric background transonic shock solution on the unit 2-sphere `S²`. -/
theorem exists_background_transonic_shock_sphere {γ c₀ θ₀ θ₁ u₀ θ_b : ℝ}
    (hγ : 1 < γ) (hc₀ : 0 < c₀)
    (hθ₀ : 0 < θ₀) (hθ : θ₀ < θ₁) (hθ₁ : θ₁ < Real.pi)
    (hu₀ : u₀ ∈ Set.Ioo (critSonicSpeed γ c₀) (maxSpeed γ c₀))
    (hnc : SphereNonChokingCondition γ c₀ θ₀ θ₁ u₀)
    (hθ_b : θ_b ∈ Set.Ioo θ₀ θ₁) :
    IsBackgroundTransonicShockSolution γ c₀ θ₀ θ₁ Real.sin u₀
      (bgExitSpeed γ c₀ θ₀ θ₁ Real.sin u₀) θ_b
      (bgPotential γ c₀ θ₀ Real.sin u₀ θ_b) :=
  exists_background_transonic_shock hγ hc₀ (isValidNozzleMetric_sin hθ₀ hθ hθ₁) hu₀
    ((sphereNonChokingCondition_iff γ c₀ θ₀ θ₁ u₀).mp hnc) hθ_b

/-! ### Necessity of a shock -/

/-- Any continuous velocity profile on `[a, b]` connecting a supersonic entry state `u(a) > c_*`
to a subsonic exit state `u(b) < c_*` must cross the critical sonic speed `c_*` at some interior
point, showing that a shock discontinuity is necessary for an everywhere non-sonic transition. -/
theorem necessity_of_shock {γ c₀ a b : ℝ} {u : ℝ → ℝ}
    (hab : a < b) (hu_cont : ContinuousOn u (Set.Icc a b))
    (ha : critSonicSpeed γ c₀ < u a) (hb : u b < critSonicSpeed γ c₀) :
    ∃ t ∈ Set.Ioo a b, u t = critSonicSpeed γ c₀ :=
  intermediate_value_Ioo' hab.le hu_cont ⟨hb, ha⟩

/-! ### Non-uniqueness of background solutions -/

/-- The exit speed determined by placing the shock at `x_b` is independent of `x_b ∈ [a, b]`. -/
theorem bgExitSpeedFromShock_eq_const {γ c₀ a b u₀ : ℝ} {n : ℝ → ℝ}
    (hγ : 1 < γ) (hc₀ : 0 < c₀) (hn : IsValidNozzleMetric a b n)
    (hu₀ : u₀ ∈ Set.Ioo (critSonicSpeed γ c₀) (maxSpeed γ c₀))
    (hnc : NonChokingCondition γ c₀ a b n u₀) :
    ∀ x_b ∈ Set.Icc a b,
      bgExitSpeedFromShock γ c₀ a b n u₀ x_b = bgExitSpeed γ c₀ a b n u₀ := by
  intro x_b hx_b
  rw [bgExitSpeedFromShock_def, bgExitSpeed_def, bgSubsonicVel_def,
    rhJump_massFlux hγ hc₀ (bgSupersonicVel_mem hγ hc₀ hn hu₀ hnc x_b hx_b),
    massFlux_bgSupersonicVel hγ hc₀ hn hu₀ hnc x_b hx_b]

/-- The derivative of the background exit speed with respect to shock position vanishes
identically on `(a, b)`. -/
theorem hasDerivAt_bgExitSpeedFromShock_eq_zero {γ c₀ a b u₀ : ℝ} {n : ℝ → ℝ}
    (hγ : 1 < γ) (hc₀ : 0 < c₀) (hn : IsValidNozzleMetric a b n)
    (hu₀ : u₀ ∈ Set.Ioo (critSonicSpeed γ c₀) (maxSpeed γ c₀))
    (hnc : NonChokingCondition γ c₀ a b n u₀) :
    ∀ x_b ∈ Set.Ioo a b,
      HasDerivAt (bgExitSpeedFromShock γ c₀ a b n u₀) 0 x_b := by
  intro x_b hx_b
  have hev : bgExitSpeedFromShock γ c₀ a b n u₀ =ᶠ[𝓝 x_b]
      fun _ => bgExitSpeed γ c₀ a b n u₀ := by
    filter_upwards [isOpen_Ioo.mem_nhds hx_b] with t ht
    exact bgExitSpeedFromShock_eq_const hγ hc₀ hn hu₀ hnc t ⟨ht.1.le, ht.2.le⟩
  exact (hasDerivAt_const x_b (bgExitSpeed γ c₀ a b n u₀)).congr_of_eventuallyEq hev

private lemma bgPotential_exit_lt {γ c₀ a b u₀ x₁ x₂ : ℝ} {n : ℝ → ℝ}
    (hγ : 1 < γ) (hc₀ : 0 < c₀) (hn : IsValidNozzleMetric a b n)
    (hu₀ : u₀ ∈ Set.Ioo (critSonicSpeed γ c₀) (maxSpeed γ c₀))
    (hnc : NonChokingCondition γ c₀ a b n u₀)
    (hx₁ : x₁ ∈ Set.Ioo a b) (hx₂ : x₂ ∈ Set.Ioo a b) (h12 : x₁ < x₂) :
    bgPotential γ c₀ a n u₀ x₁ b < bgPotential γ c₀ a n u₀ x₂ b := by
  have hcont_sup : ContinuousOn (bgSupersonicVel γ c₀ a n u₀) (Set.Icc a b) :=
    fun t ht => (contDiffAt_bgSupersonicVel hγ hc₀ hn hu₀ hnc t ht).continuousAt.continuousWithinAt
  have hcont_sub : ContinuousOn (bgSubsonicVel γ c₀ a n u₀) (Set.Icc a b) :=
    fun t ht => (contDiffAt_bgSubsonicVel hγ hc₀ hn hu₀ hnc t ht).continuousAt.continuousWithinAt
  have hsub_icc : ∀ p q : ℝ, p ∈ Set.Icc a b → q ∈ Set.Icc a b → Set.uIcc p q ⊆ Set.Icc a b := by
    intro p q hp hq s hs
    exact ⟨le_trans (le_min hp.1 hq.1) hs.1, le_trans hs.2 (max_le hp.2 hq.2)⟩
  have hint_sup : ∀ p q : ℝ, p ∈ Set.Icc a b → q ∈ Set.Icc a b →
      IntervalIntegrable (bgSupersonicVel γ c₀ a n u₀) volume p q :=
    fun p q hp hq => (hcont_sup.mono (hsub_icc p q hp hq)).intervalIntegrable
  have hint_sub : ∀ p q : ℝ, p ∈ Set.Icc a b → q ∈ Set.Icc a b →
      IntervalIntegrable (bgSubsonicVel γ c₀ a n u₀) volume p q :=
    fun p q hp hq => (hcont_sub.mono (hsub_icc p q hp hq)).intervalIntegrable
  have ha : a ∈ Set.Icc a b := ⟨le_rfl, (metric_lt hn).le⟩
  have hb : b ∈ Set.Icc a b := ⟨(metric_lt hn).le, le_rfl⟩
  have hx₁_c : x₁ ∈ Set.Icc a b := ⟨hx₁.1.le, hx₁.2.le⟩
  have hx₂_c : x₂ ∈ Set.Icc a b := ⟨hx₂.1.le, hx₂.2.le⟩
  have hpot1 : bgPotential γ c₀ a n u₀ x₁ b =
      (∫ s in a..x₁, bgSupersonicVel γ c₀ a n u₀ s) +
        (∫ s in x₁..x₂, bgSubsonicVel γ c₀ a n u₀ s) +
        ∫ s in x₂..b, bgSubsonicVel γ c₀ a n u₀ s := by
    rw [bgPotential_def, ite_eq_right_iff.mpr fun h => absurd h (not_le_of_gt hx₁.2),
      bgSubsonicPot_def, bgSupersonicPot_def,
      ← intervalIntegral.integral_add_adjacent_intervals
        (hint_sub x₁ x₂ hx₁_c hx₂_c) (hint_sub x₂ b hx₂_c hb), add_assoc]
  have hpot2 : bgPotential γ c₀ a n u₀ x₂ b =
      (∫ s in a..x₁, bgSupersonicVel γ c₀ a n u₀ s) +
        (∫ s in x₁..x₂, bgSupersonicVel γ c₀ a n u₀ s) +
        ∫ s in x₂..b, bgSubsonicVel γ c₀ a n u₀ s := by
    rw [bgPotential_def, ite_eq_right_iff.mpr fun h => absurd h (not_le_of_gt hx₂.2),
      bgSubsonicPot_def, bgSupersonicPot_def,
      ← intervalIntegral.integral_add_adjacent_intervals
        (hint_sup a x₁ ha hx₁_c) (hint_sup x₁ x₂ hx₁_c hx₂_c)]
  have hdiff : bgPotential γ c₀ a n u₀ x₂ b - bgPotential γ c₀ a n u₀ x₁ b =
      ∫ s in x₁..x₂, (bgSupersonicVel γ c₀ a n u₀ s - bgSubsonicVel γ c₀ a n u₀ s) := by
    rw [hpot1, hpot2, intervalIntegral.integral_sub
      (hint_sup x₁ x₂ hx₁_c hx₂_c) (hint_sub x₁ x₂ hx₁_c hx₂_c)]
    ring
  have hpos : 0 < ∫ s in x₁..x₂,
      (bgSupersonicVel γ c₀ a n u₀ s - bgSubsonicVel γ c₀ a n u₀ s) := by
    have hsub12 : Set.Icc x₁ x₂ ⊆ Set.Icc a b :=
      fun s hs => ⟨hx₁.1.le.trans hs.1, hs.2.trans hx₂.2.le⟩
    have hcont_diff : ContinuousOn
        (fun s => bgSupersonicVel γ c₀ a n u₀ s - bgSubsonicVel γ c₀ a n u₀ s)
        (Set.Icc x₁ x₂) :=
      (hcont_sup.mono hsub12).sub (hcont_sub.mono hsub12)
    have hnonneg : ∀ s ∈ Set.Ioc x₁ x₂,
        0 ≤ bgSupersonicVel γ c₀ a n u₀ s - bgSubsonicVel γ c₀ a n u₀ s := by
      intro s hs
      have hsup := bgSupersonicVel_mem hγ hc₀ hn hu₀ hnc s (hsub12 ⟨hs.1.le, hs.2⟩)
      have hsub := bgSubsonicVel_mem hγ hc₀ hn hu₀ hnc s (hsub12 ⟨hs.1.le, hs.2⟩)
      linarith [hsup.1, hsub.2]
    have hstrict : 0 < bgSupersonicVel γ c₀ a n u₀ x₁ - bgSubsonicVel γ c₀ a n u₀ x₁ := by
      have hsup := bgSupersonicVel_mem hγ hc₀ hn hu₀ hnc x₁ hx₁_c
      have hsub := bgSubsonicVel_mem hγ hc₀ hn hu₀ hnc x₁ hx₁_c
      linarith [hsup.1, hsub.2]
    exact intervalIntegral.integral_pos h12 hcont_diff hnonneg ⟨x₁, ⟨le_rfl, h12.le⟩, hstrict⟩
  linarith

/-- Non-uniqueness of background transonic shock solutions: distinct shock locations
`x_b1 ≠ x_b2` in `(a, b)` yield distinct background solutions (differing already in their exit
potential values at `b`) for the same boundary speeds `u₀` and `u₁ = bgExitSpeed γ c₀ a b n u₀`. -/
theorem background_shock_nonuniqueness {γ c₀ a b u₀ x_b1 x_b2 : ℝ} {n : ℝ → ℝ}
    (hγ : 1 < γ) (hc₀ : 0 < c₀) (hn : IsValidNozzleMetric a b n)
    (hu₀ : u₀ ∈ Set.Ioo (critSonicSpeed γ c₀) (maxSpeed γ c₀))
    (hnc : NonChokingCondition γ c₀ a b n u₀)
    (hx₁ : x_b1 ∈ Set.Ioo a b) (hx₂ : x_b2 ∈ Set.Ioo a b) (hne : x_b1 ≠ x_b2) :
    IsBackgroundTransonicShockSolution γ c₀ a b n u₀ (bgExitSpeed γ c₀ a b n u₀) x_b1
      (bgPotential γ c₀ a n u₀ x_b1) ∧
    IsBackgroundTransonicShockSolution γ c₀ a b n u₀ (bgExitSpeed γ c₀ a b n u₀) x_b2
      (bgPotential γ c₀ a n u₀ x_b2) ∧
    bgPotential γ c₀ a n u₀ x_b1 b ≠ bgPotential γ c₀ a n u₀ x_b2 b := by
  refine ⟨exists_background_transonic_shock hγ hc₀ hn hu₀ hnc hx₁,
    exists_background_transonic_shock hγ hc₀ hn hu₀ hnc hx₂, ?_⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (bgPotential_exit_lt hγ hc₀ hn hu₀ hnc hx₁ hx₂ hlt).ne
  · exact (bgPotential_exit_lt hγ hc₀ hn hu₀ hnc hx₂ hx₁ hgt).ne'

/-! ### Algebraic equivalence of the background mass-flux system -/

/-- For any shock position `x_b ∈ [a, b]`, the triple `(bgSupersonicVel ... x_b,
bgSubsonicVel ... x_b, bgExitSpeed ...)` is the unique solution `(u_m, u_p, u₁)` with supersonic
`u_m ∈ (c_*, u_max)` and subsonic `u_p, u₁ ∈ (0, c_*)` to the algebraic mass-flux system. -/
theorem background_algebraic_system_unique {γ c₀ a b u₀ x_b u_m u_p u₁ : ℝ} {n : ℝ → ℝ}
    (hγ : 1 < γ) (hc₀ : 0 < c₀) (hn : IsValidNozzleMetric a b n)
    (hu₀ : u₀ ∈ Set.Ioo (critSonicSpeed γ c₀) (maxSpeed γ c₀))
    (hnc : NonChokingCondition γ c₀ a b n u₀) (hx_b : x_b ∈ Set.Icc a b) :
    (u_m ∈ Set.Ioo (critSonicSpeed γ c₀) (maxSpeed γ c₀) ∧
      u_p ∈ Set.Ioo 0 (critSonicSpeed γ c₀) ∧
      u₁ ∈ Set.Ioo 0 (critSonicSpeed γ c₀) ∧
      massFlux γ c₀ u₀ * n a = massFlux γ c₀ u_m * n x_b ∧
      massFlux γ c₀ u_m * n x_b = massFlux γ c₀ u_p * n x_b ∧
      massFlux γ c₀ u_p * n x_b = massFlux γ c₀ u₁ * n b) ↔
    (u_m = bgSupersonicVel γ c₀ a n u₀ x_b ∧
      u_p = bgSubsonicVel γ c₀ a n u₀ x_b ∧
      u₁ = bgExitSpeed γ c₀ a b n u₀) := by
  have hb : b ∈ Set.Icc a b := ⟨(metric_lt hn).le, le_rfl⟩
  have hnx : n x_b ≠ 0 := (metric_pos hn x_b hx_b).ne'
  have hnb : n b ≠ 0 := (metric_pos hn b hb).ne'
  have hmx := bgFlux_bounds hγ hc₀ hn hu₀ hnc hx_b
  have hmb := bgFlux_bounds hγ hc₀ hn hu₀ hnc hb
  constructor
  · rintro ⟨hum, hup, hu1, h1, h2, h3⟩
    have hFm : massFlux γ c₀ u_m = massFlux γ c₀ u₀ * n a / n x_b := by
      rw [eq_div_iff hnx]
      exact h1.symm
    have hFp : massFlux γ c₀ u_p = massFlux γ c₀ u₀ * n a / n x_b := by
      rw [eq_div_iff hnx]
      exact (h1.trans h2).symm
    have hF1 : massFlux γ c₀ u₁ = massFlux γ c₀ u₀ * n a / n b := by
      rw [eq_div_iff hnb]
      exact (h1.trans (h2.trans h3)).symm
    refine ⟨?_, ?_, ?_⟩
    · rw [bgSupersonicVel_def]
      exact supersonicRoot_unique hγ hc₀ hmx.1 hmx.2 hum hFm
    · rw [bgSubsonicVel_def]
      exact subsonicRoot_unique hγ hc₀ hmx.1 hmx.2 hup hFp
    · rw [bgExitSpeed_def, bgSubsonicVel_def]
      exact subsonicRoot_unique hγ hc₀ hmb.1 hmb.2 hu1 hF1
  · rintro ⟨rfl, rfl, rfl⟩
    have h1 := (massFlux_bgSupersonicVel hγ hc₀ hn hu₀ hnc x_b hx_b).symm
    have h2 := (massFlux_bgSubsonicVel hγ hc₀ hn hu₀ hnc x_b hx_b).symm
    have h3 := (massFlux_bgSubsonicVel hγ hc₀ hn hu₀ hnc b hb).symm
    refine ⟨bgSupersonicVel_mem hγ hc₀ hn hu₀ hnc x_b hx_b,
      bgSubsonicVel_mem hγ hc₀ hn hu₀ hnc x_b hx_b,
      bgExitSpeed_mem hγ hc₀ hn hu₀ hnc,
      h1, h1.symm.trans h2, ?_⟩
    rw [bgExitSpeed_def]
    exact h2.symm.trans h3

end Papers.arxiv_2508_16904
