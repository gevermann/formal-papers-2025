module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wen-Long Jin, Irene Martinez, "Monotone
   three-dimensional surface and equivalent formulations of the generalized bathtub model",
   arXiv:2505.10014 (v1), https://arxiv.org/abs/2505.10014v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.PlanarPartial
public import Papers.arxiv_2505_10014.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Monotone Three-Dimensional Surface of the Generalized Bathtub Model

This module formalizes Section 2.1 of `arXiv:2505.10014v1` under standard Lean axioms. We establish
the differential, asymptotic, and monotonicity properties of cumulative travel demand $F(t, x)$,
the characteristic-distance ordering invariance along relative-space trajectories, and the boundary
values and three-dimensional monotonicity of the cumulative flow surface $N(t, x)$ in both time and
space.

## Main declarations

* `hasDerivAt_totalEntering`, `hasDerivAt_cumulDemand`, `partialFst_cumulDemand`,
  `tendsto_cumulDemand_atTop`, `cumulDemand_mono_time`, `cumulDemand_strictMono_time`,
  `cumulDemand_mono_space`, `cumulDemand_strictMono_space`: time derivatives, spatial infinity
  limit $F(t, \infty) = F(t)$, and monotonicity of $F(t)$ and $F(t, x)$.
* `monotoneOn_networkTravelDist`, `remDistAt_lt_iff_charDist_lt`, `remDistAt_le_iff_charDist_le`:
  monotonicity of $z(t)$ for nonnegative speeds and equivalence between remaining-distance order
  and characteristic-distance order.
* `cumulFlow_zero_zero`, `cumulFlow_zero_eq_cumulDemand_zero`, `tendsto_cumulFlow_atTop`,
  `tendsto_remTrips_atTop_zero`, `cumulFlow_mono_space`, `cumulFlow_mono_time`,
  `cumulFlow_strictMono_space`, `cumulFlow_strictMono_time`: boundary limits and three-dimensional
  surface monotonicity of $N(t, x)$.

## Source correspondence

* `WA20-01_v13-arxiv.tex` (`arXiv:2505.10014v1`):
  * Section 2.1, Eqs. (1)–(2) (lines 187–199): `hasDerivAt_cumulDemand`, `partialFst_cumulDemand`,
    `tendsto_cumulDemand_atTop`, `cumulDemand_mono_time`, `cumulDemand_strictMono_time`,
    `cumulDemand_mono_space`, `cumulDemand_strictMono_space`.
  * Section 2.1, Eqs. (3)–(4) (lines 210–219): `remDistAt_lt_iff_charDist_lt`,
    `remDistAt_le_iff_charDist_le`.
  * Section 2.1, Theorem 2.1 (`\label{thm:N-def}`, lines 228–234): `cumulFlow_zero_zero`,
    `cumulFlow_zero_eq_cumulDemand_zero`, `tendsto_cumulFlow_atTop`, `cumulFlow_mono_space`,
    `cumulFlow_mono_time`, `cumulFlow_strictMono_space`, `cumulFlow_strictMono_time`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped Interval

namespace Papers.arxiv_2505_10014

/-! ### 1. Cumulative Demand Derivative, Asymptotics, and Monotonicity -/

section CumulDemand

private theorem intervalIntegrable_subinterval {g : ℝ → ℝ} {T a b : ℝ} (hT : 0 ≤ T)
    (hg : IntervalIntegrable g volume 0 T) (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T) :
    IntervalIntegrable g volume a b :=
  hg.mono_set ((uIcc_subset_Icc ha hb).trans (by rw [uIcc_of_le hT]))

private theorem integral_pos_of_continuousOn_Ioo {g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hg : ContinuousOn g (Icc a b)) (hpos : ∀ s ∈ Ioo a b, 0 < g s) :
    0 < ∫ s in a..b, g s := by
  have hle : a ≤ b := hab.le
  have hg_uIcc : ContinuousOn g [[a, b]] := by rwa [uIcc_of_le hle]
  have hint : IntervalIntegrable g volume a b := hg_uIcc.intervalIntegrable
  have ha_mem : a ∈ [[a, b]] := by rw [uIcc_of_le hle]; exact left_mem_Icc.mpr hle
  have hprim : ContinuousOn (fun u ↦ ∫ s in a..u, g s) [[a, b]] :=
    intervalIntegral.continuousOn_primitive_interval' hint ha_mem
  rw [uIcc_of_le hle] at hprim
  have hstrict : StrictMonoOn (fun u ↦ ∫ s in a..u, g s) (Icc a b) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc a b) hprim fun u hu ↦ ?_
    rw [interior_Icc] at hu
    have hint_u : IntervalIntegrable g volume a u :=
      hint.mono_set ((uIcc_subset_Icc (left_mem_Icc.mpr hle) (Ioo_subset_Icc_self hu)).trans
        (by rw [uIcc_of_le hle]))
    have hmeas : StronglyMeasurableAtFilter g (𝓝 u) :=
      (hg.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo u hu
    rw [(intervalIntegral.integral_hasDerivAt_right hint_u hmeas
      (hg.continuousAt (Icc_mem_nhds hu.1 hu.2))).deriv]
    exact hpos u hu
  simpa using hstrict (left_mem_Icc.mpr hle) (right_mem_Icc.mpr hle) hab

/-- Time derivative of total entering trips $F(t) = F_{0,\infty} + \int_0^t f(s)\,\mathrm{d}s$
at an interior time $t \in (0, T)$. -/
theorem hasDerivAt_totalEntering {F₀_inf : ℝ} {f : ℝ → ℝ} {T t : ℝ} (hT : 0 ≤ T)
    (hf : ContinuousOn f (Icc 0 T)) (ht : t ∈ Ioo 0 T) :
    HasDerivAt (totalEntering F₀_inf f) (f t) t := by
  simpa [totalEntering_def, networkTravelDist_def] using
    (hasDerivAt_networkTravelDist hT hf ht).const_add F₀_inf

/-- Ordinary derivative form of `hasDerivAt_totalEntering`. -/
theorem deriv_totalEntering {F₀_inf : ℝ} {f : ℝ → ℝ} {T t : ℝ} (hT : 0 ≤ T)
    (hf : ContinuousOn f (Icc 0 T)) (ht : t ∈ Ioo 0 T) :
    deriv (totalEntering F₀_inf f) t = f t :=
  (hasDerivAt_totalEntering hT hf ht).deriv

/-- Time derivative of cumulative demand $F(t, x)$ at an interior time $t \in (0, T)$:
$\partial_t F(t, x) = f(t, x)$. -/
theorem hasDerivAt_cumulDemand {F₀ f : ℝ → ℝ} {φ : ℝ → ℝ → ℝ} {T t x : ℝ} (hT : 0 ≤ T)
    (hfφ : ContinuousOn (fun s ↦ enteringRate f φ s x) (Icc 0 T)) (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun s ↦ cumulDemand F₀ f φ s x) (enteringRate f φ t x) t := by
  simpa [cumulDemand_def, networkTravelDist_def] using
    (hasDerivAt_networkTravelDist hT hfφ ht).const_add (F₀ x)

/-- Planar first-coordinate partial derivative of `cumulDemand`:
$\partial_t F(t, x) = f(t, x)$ for $t \in (0, T)$. -/
theorem partialFst_cumulDemand {F₀ f : ℝ → ℝ} {φ : ℝ → ℝ → ℝ} {T t x : ℝ} (hT : 0 ≤ T)
    (hfφ : ContinuousOn (fun s ↦ enteringRate f φ s x) (Icc 0 T)) (ht : t ∈ Ioo 0 T) :
    partialFst (Function.uncurry (cumulDemand F₀ f φ)) (t, x) = enteringRate f φ t x :=
  (hasDerivAt_cumulDemand hT hfφ ht).deriv

/-- Spatial infinity limit of cumulative demand: as $x \to +\infty$, $F(t, x) \to F(t)$ when
$F_0(x) \to F_{0,\infty}$ and $\phi(s, x) \to 1$ boundedly on $[0, t]$. -/
theorem tendsto_cumulDemand_atTop {F₀_inf : ℝ} {F₀ f : ℝ → ℝ} {φ : ℝ → ℝ → ℝ}
    {t : ℝ} (ht : 0 ≤ t) (hF₀_lim : Tendsto F₀ atTop (𝓝 F₀_inf))
    (hf_int : IntervalIntegrable f volume 0 t)
    (hφ_lim : ∀ s ∈ Icc 0 t, Tendsto (φ s) atTop (𝓝 1))
    (hφ_le : ∀ s ∈ Icc 0 t, ∀ y : ℝ, |φ s y| ≤ 1)
    (hint : ∀ x : ℝ, IntervalIntegrable (fun s ↦ enteringRate f φ s x) volume 0 t) :
    Tendsto (fun x ↦ cumulDemand F₀ f φ t x) atTop (𝓝 (totalEntering F₀_inf f t)) := by
  have hint_lim : Tendsto (fun x ↦ ∫ s in (0 : ℝ)..t, enteringRate f φ s x)
      atTop (𝓝 (∫ s in (0 : ℝ)..t, f s)) := by
    simp only [intervalIntegral.integral_of_le ht]
    refine tendsto_integral_filter_of_dominated_convergence (fun s ↦ ‖f s‖)
      (Filter.Eventually.of_forall fun x ↦ (hint x).1.aestronglyMeasurable) ?_ hf_int.1.norm ?_
    · refine Filter.Eventually.of_forall fun x ↦ ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      rw [enteringRate_apply, Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg _) (hφ_le s (Ioc_subset_Icc_self hs) x)
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      simpa [enteringRate_apply] using (hφ_lim s (Ioc_subset_Icc_self hs)).const_mul (f s)
  simpa [cumulDemand_apply, totalEntering_apply] using hF₀_lim.add hint_lim

/-- Cumulative demand $F(t, x)$ is nondecreasing in time on $[0, T]$ when the entering rate
$f(s, x)$ is nonnegative. -/
theorem cumulDemand_mono_time {F₀ f : ℝ → ℝ} {φ : ℝ → ℝ → ℝ} {T t₁ t₂ x : ℝ} (hT : 0 ≤ T)
    (ht₁ : t₁ ∈ Icc 0 T) (ht₂ : t₂ ∈ Icc 0 T) (ht₁₂ : t₁ ≤ t₂)
    (hint : IntervalIntegrable (fun s ↦ enteringRate f φ s x) volume 0 T)
    (hnonneg : ∀ s ∈ Icc t₁ t₂, 0 ≤ enteringRate f φ s x) :
    cumulDemand F₀ f φ t₁ x ≤ cumulDemand F₀ f φ t₂ x := by
  have hint₁ := intervalIntegrable_subinterval hT hint (left_mem_Icc.mpr hT) ht₁
  have hint₂ := intervalIntegrable_subinterval hT hint ht₁ ht₂
  rw [cumulDemand_apply, cumulDemand_apply,
    ← intervalIntegral.integral_add_adjacent_intervals hint₁ hint₂]
  have hge : 0 ≤ ∫ s in t₁..t₂, enteringRate f φ s x :=
    intervalIntegral.integral_nonneg ht₁₂ hnonneg
  linarith

/-- Cumulative demand $F(t, x)$ is strictly increasing in time on $[0, T]$ when the entering rate
$s \mapsto f(s, x)$ is continuous on $[0, T]$ and strictly positive on $(0, T)$. -/
theorem cumulDemand_strictMono_time {F₀ f : ℝ → ℝ} {φ : ℝ → ℝ → ℝ} {T t₁ t₂ x : ℝ}
    (hT : 0 ≤ T) (ht₁ : t₁ ∈ Icc 0 T) (ht₂ : t₂ ∈ Icc 0 T) (ht₁₂ : t₁ < t₂)
    (hcont : ContinuousOn (fun s ↦ enteringRate f φ s x) (Icc 0 T))
    (hpos : ∀ s ∈ Ioo 0 T, 0 < enteringRate f φ s x) :
    cumulDemand F₀ f φ t₁ x < cumulDemand F₀ f φ t₂ x := by
  have hc_u : ContinuousOn (fun s ↦ enteringRate f φ s x) [[0, T]] := by rwa [uIcc_of_le hT]
  have hint : IntervalIntegrable (fun s ↦ enteringRate f φ s x) volume 0 T :=
    hc_u.intervalIntegrable
  have hint₁ := intervalIntegrable_subinterval hT hint (left_mem_Icc.mpr hT) ht₁
  have hint₂ := intervalIntegrable_subinterval hT hint ht₁ ht₂
  rw [cumulDemand_apply, cumulDemand_apply,
    ← intervalIntegral.integral_add_adjacent_intervals hint₁ hint₂]
  have hgt : 0 < ∫ s in t₁..t₂, enteringRate f φ s x :=
    integral_pos_of_continuousOn_Ioo ht₁₂ (hcont.mono (Icc_subset_Icc ht₁.1 ht₂.2))
      fun s hs ↦ hpos s ⟨lt_of_le_of_lt ht₁.1 hs.1, lt_of_lt_of_le hs.2 ht₂.2⟩
  linarith

/-- Cumulative demand $F(t, x)$ is nondecreasing in space on $S$ when $F_0$ and each slice
$y \mapsto \phi(s, y)$ are monotone on $S$ and $f(s) \ge 0$ on $[0, t]$. -/
theorem cumulDemand_mono_space {F₀ f : ℝ → ℝ} {φ : ℝ → ℝ → ℝ} {S : Set ℝ} {t x₁ x₂ : ℝ}
    (ht : 0 ≤ t) (hF₀ : MonotoneOn F₀ S) (hf : ∀ s ∈ Icc 0 t, 0 ≤ f s)
    (hφ : ∀ s ∈ Icc 0 t, MonotoneOn (φ s) S)
    (hint₁ : IntervalIntegrable (fun s ↦ enteringRate f φ s x₁) volume 0 t)
    (hint₂ : IntervalIntegrable (fun s ↦ enteringRate f φ s x₂) volume 0 t)
    (hx₁ : x₁ ∈ S) (hx₂ : x₂ ∈ S) (hx : x₁ ≤ x₂) :
    cumulDemand F₀ f φ t x₁ ≤ cumulDemand F₀ f φ t x₂ := by
  rw [cumulDemand_apply, cumulDemand_apply]
  refine add_le_add (hF₀ hx₁ hx₂ hx)
    (intervalIntegral.integral_mono_on ht hint₁ hint₂ fun s hs ↦ ?_)
  exact mul_le_mul_of_nonneg_left (hφ s hs hx₁ hx₂ hx) (hf s hs)

/-- Cumulative demand $F(t, x)$ is strictly increasing in space on $S$ for $t \in (0, T]$ when
$F_0$ is monotone on $S$, $f$ is continuous with $f(s) > 0$ on $(0, t)$, and each slice
$y \mapsto \phi(s, y)$ is strictly monotone on $S$. -/
theorem cumulDemand_strictMono_space {F₀ f : ℝ → ℝ} {φ : ℝ → ℝ → ℝ} {S : Set ℝ}
    {T t x₁ x₂ : ℝ} (ht : 0 < t) (htT : t ≤ T) (hF₀ : MonotoneOn F₀ S)
    (hf_cont : ContinuousOn f (Icc 0 T)) (hf_pos : ∀ s ∈ Ioo 0 t, 0 < f s)
    (hφ_cont₁ : ContinuousOn (fun s ↦ φ s x₁) (Icc 0 T))
    (hφ_cont₂ : ContinuousOn (fun s ↦ φ s x₂) (Icc 0 T))
    (hφ_strict : ∀ s ∈ Ioo 0 t, StrictMonoOn (φ s) S)
    (hx₁ : x₁ ∈ S) (hx₂ : x₂ ∈ S) (hx : x₁ < x₂) :
    cumulDemand F₀ f φ t x₁ < cumulDemand F₀ f φ t x₂ := by
  have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right htT
  have hc₁ : ContinuousOn (fun s ↦ enteringRate f φ s x₁) (Icc 0 t) :=
    (hf_cont.mono hsub).mul (hφ_cont₁.mono hsub)
  have hc₂ : ContinuousOn (fun s ↦ enteringRate f φ s x₂) (Icc 0 t) :=
    (hf_cont.mono hsub).mul (hφ_cont₂.mono hsub)
  have hc₁_u : ContinuousOn (fun s ↦ enteringRate f φ s x₁) [[0, t]] := by rwa [uIcc_of_le ht.le]
  have hc₂_u : ContinuousOn (fun s ↦ enteringRate f φ s x₂) [[0, t]] := by rwa [uIcc_of_le ht.le]
  have hdiff_pos : 0 < ∫ s in (0 : ℝ)..t, (enteringRate f φ s x₂ - enteringRate f φ s x₁) :=
    integral_pos_of_continuousOn_Ioo ht (hc₂.sub hc₁) fun s hs ↦
      sub_pos.mpr (mul_lt_mul_of_pos_left (hφ_strict s hs hx₁ hx₂ hx) (hf_pos s hs))
  rw [intervalIntegral.integral_sub hc₂_u.intervalIntegrable
    hc₁_u.intervalIntegrable] at hdiff_pos
  have hF₀_le := hF₀ hx₁ hx₂ hx.le
  rw [cumulDemand_apply, cumulDemand_apply]
  linarith

end CumulDemand

/-! ### 2. Nonnegative Speed Monotonicity and Characteristic Distance Ordering -/

section CharDistOrder

/-- When $v$ is integrable and nonnegative on $[0, T]$, `networkTravelDist v` is monotone on
$[0, T]$. -/
theorem monotoneOn_networkTravelDist {v : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hv_int : IntervalIntegrable v volume 0 T) (hv_nonneg : ∀ s ∈ Icc 0 T, 0 ≤ v s) :
    MonotoneOn (networkTravelDist v) (Icc 0 T) := by
  intro t₁ ht₁ t₂ ht₂ ht₁₂
  have hint₁ := intervalIntegrable_subinterval hT hv_int (left_mem_Icc.mpr hT) ht₁
  have hint₂ := intervalIntegrable_subinterval hT hv_int ht₁ ht₂
  rw [networkTravelDist_apply, networkTravelDist_apply,
    ← intervalIntegral.integral_add_adjacent_intervals hint₁ hint₂]
  have hge : 0 ≤ ∫ s in t₁..t₂, v s :=
    intervalIntegral.integral_nonneg ht₁₂ fun s hs ↦
      hv_nonneg s ⟨ht₁.1.trans hs.1, hs.2.trans ht₂.2⟩
  linarith

/-- When $v$ is integrable and nonnegative on $[0, T]$, $z(t) \ge 0$ for every $t \in [0, T]$. -/
theorem networkTravelDist_nonneg {v : ℝ → ℝ} {T t : ℝ} (hT : 0 ≤ T)
    (hv_int : IntervalIntegrable v volume 0 T) (hv_nonneg : ∀ s ∈ Icc 0 T, 0 ≤ v s)
    (ht : t ∈ Icc 0 T) :
    0 ≤ networkTravelDist v t := by
  simpa using monotoneOn_networkTravelDist hT hv_int hv_nonneg (left_mem_Icc.mpr hT) ht ht.1

/-- Remaining distance at time $s$ expressed via characteristic distance:
$y = \theta - z(s)$. -/
theorem remDistAt_eq_charDist_sub (v : ℝ → ℝ) (s t x : ℝ) :
    remDistAt v s t x = charDist v t x - networkTravelDist v s := rfl

/-- Strict order invariance: Trip 1 has a strictly smaller remaining distance than Trip 2 at time
$s$ if and only if Trip 1 has a strictly shorter characteristic distance than Trip 2. -/
@[simp]
theorem remDistAt_lt_iff_charDist_lt (v : ℝ → ℝ) (s t₁ x₁ t₂ x₂ : ℝ) :
    remDistAt v s t₁ x₁ < remDistAt v s t₂ x₂ ↔ charDist v t₁ x₁ < charDist v t₂ x₂ :=
  sub_lt_sub_iff_right (networkTravelDist v s)

/-- Weak order invariance: Trip 1 has remaining distance at most Trip 2's at time $s$ if and only
if Trip 1's characteristic distance is at most Trip 2's. -/
@[simp]
theorem remDistAt_le_iff_charDist_le (v : ℝ → ℝ) (s t₁ x₁ t₂ x₂ : ℝ) :
    remDistAt v s t₁ x₁ ≤ remDistAt v s t₂ x₂ ↔ charDist v t₁ x₁ ≤ charDist v t₂ x₂ :=
  sub_le_sub_iff_right (networkTravelDist v s)

/-- At a common observation time $t$, strict characteristic-distance order coincides with strict
remaining-distance order. -/
@[simp]
theorem charDist_lt_charDist_iff (v : ℝ → ℝ) (t x₁ x₂ : ℝ) :
    charDist v t x₁ < charDist v t x₂ ↔ x₁ < x₂ :=
  add_lt_add_iff_right (networkTravelDist v t)

/-- At a common observation time $t$, weak characteristic-distance order coincides with weak
remaining-distance order. -/
@[simp]
theorem charDist_le_charDist_iff (v : ℝ → ℝ) (t x₁ x₂ : ℝ) :
    charDist v t x₁ ≤ charDist v t x₂ ↔ x₁ ≤ x₂ :=
  add_le_add_iff_right (networkTravelDist v t)

end CharDistOrder

/-! ### 3. Boundary Values and Surface Monotonicity of $N(t, x)$ -/

section SurfaceProperties

/-- Initial-origin value: if $F_0(0) = 0$, then $N(0, 0) = 0$. -/
theorem cumulFlow_zero_zero {F₀ : ℝ → ℝ} (f : ℝ → ℝ) (φ : ℝ → ℝ → ℝ) (v : ℝ → ℝ)
    (hF₀ : F₀ 0 = 0) :
    cumulFlow F₀ f φ v 0 0 = 0 := by
  simp [hF₀]

/-- Initial slice identity: $N(0, x) = F(0, x)$ for all $x \in \mathbb{R}$. -/
theorem cumulFlow_zero_eq_cumulDemand_zero (F₀ f : ℝ → ℝ) (φ : ℝ → ℝ → ℝ) (v : ℝ → ℝ) (x : ℝ) :
    cumulFlow F₀ f φ v 0 x = cumulDemand F₀ f φ 0 x := by
  simp

/-- Spatial infinity limit of cumulative flow: as $x \to +\infty$, $N(t, x) \to F(t)$ when
$F_0(y) \to F_{0,\infty}$ and $\phi(s, y) \to 1$ boundedly on $[0, t]$. -/
theorem tendsto_cumulFlow_atTop {F₀_inf : ℝ} {F₀ f : ℝ → ℝ} {φ : ℝ → ℝ → ℝ} {v : ℝ → ℝ}
    {t : ℝ} (ht : 0 ≤ t) (hF₀_lim : Tendsto F₀ atTop (𝓝 F₀_inf))
    (hf_int : IntervalIntegrable f volume 0 t)
    (hφ_lim : ∀ s ∈ Icc 0 t, Tendsto (φ s) atTop (𝓝 1))
    (hφ_le : ∀ s ∈ Icc 0 t, ∀ y : ℝ, |φ s y| ≤ 1)
    (hint : ∀ x : ℝ, IntervalIntegrable
      (fun s ↦ enteringRate f φ s (x + networkTravelDist v t - networkTravelDist v s))
      volume 0 t) :
    Tendsto (fun x ↦ cumulFlow F₀ f φ v t x) atTop (𝓝 (totalEntering F₀_inf f t)) := by
  have hF₀_shift : Tendsto (fun x ↦ F₀ (x + networkTravelDist v t)) atTop (𝓝 F₀_inf) :=
    hF₀_lim.comp (tendsto_atTop_add_const_right atTop (networkTravelDist v t) tendsto_id)
  have hint_lim : Tendsto
      (fun x ↦ ∫ s in (0 : ℝ)..t,
        enteringRate f φ s (x + networkTravelDist v t - networkTravelDist v s))
      atTop (𝓝 (∫ s in (0 : ℝ)..t, f s)) := by
    simp only [intervalIntegral.integral_of_le ht]
    refine tendsto_integral_filter_of_dominated_convergence (fun s ↦ ‖f s‖)
      (Filter.Eventually.of_forall fun x ↦ (hint x).1.aestronglyMeasurable) ?_ hf_int.1.norm ?_
    · refine Filter.Eventually.of_forall fun x ↦ ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      rw [enteringRate_apply, Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg _) (hφ_le s (Ioc_subset_Icc_self hs) _)
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have hshift : Tendsto (fun x ↦ x + networkTravelDist v t - networkTravelDist v s)
          atTop atTop := by
        simpa [add_sub_assoc] using
          tendsto_atTop_add_const_right atTop
            (networkTravelDist v t - networkTravelDist v s) tendsto_id
      simpa [enteringRate_apply] using
        ((hφ_lim s (Ioc_subset_Icc_self hs)).comp hshift).const_mul (f s)
  simpa [cumulFlow_apply, totalEntering_apply] using hF₀_shift.add hint_lim

/-- Spatial infinity limit of remaining active trips: as $x \to +\infty$, $K(t, x) \to 0$. -/
theorem tendsto_remTrips_atTop_zero {F₀_inf : ℝ} {F₀ f : ℝ → ℝ} {φ : ℝ → ℝ → ℝ} {v : ℝ → ℝ}
    {t : ℝ} (ht : 0 ≤ t) (hF₀_lim : Tendsto F₀ atTop (𝓝 F₀_inf))
    (hf_int : IntervalIntegrable f volume 0 t)
    (hφ_lim : ∀ s ∈ Icc 0 t, Tendsto (φ s) atTop (𝓝 1))
    (hφ_le : ∀ s ∈ Icc 0 t, ∀ y : ℝ, |φ s y| ≤ 1)
    (hint : ∀ x : ℝ, IntervalIntegrable
      (fun s ↦ enteringRate f φ s (x + networkTravelDist v t - networkTravelDist v s))
      volume 0 t) :
    Tendsto (fun x ↦ remTrips F₀_inf F₀ f φ v t x) atTop (𝓝 0) := by
  have h := (tendsto_const_nhds (x := totalEntering F₀_inf f t)).sub
    (tendsto_cumulFlow_atTop ht hF₀_lim hf_int hφ_lim hφ_le hint)
  simpa [remTrips_apply, sub_self] using h

/-- Spatial monotonicity of $N(t, x)$: for $t \ge 0$, if $F_0$ is monotone, $f(s) \ge 0$ on
$[0, t]$, and each $y \mapsto \phi(s, y)$ is monotone, then $x_1 \le x_2 \implies
N(t, x_1) \le N(t, x_2)$. -/
theorem cumulFlow_mono_space {F₀ f : ℝ → ℝ} {φ : ℝ → ℝ → ℝ} {v : ℝ → ℝ} {t x₁ x₂ : ℝ}
    (ht : 0 ≤ t) (hF₀ : Monotone F₀) (hf : ∀ s ∈ Icc 0 t, 0 ≤ f s)
    (hφ : ∀ s ∈ Icc 0 t, Monotone (φ s))
    (hint₁ : IntervalIntegrable
      (fun s ↦ enteringRate f φ s (x₁ + networkTravelDist v t - networkTravelDist v s))
      volume 0 t)
    (hint₂ : IntervalIntegrable
      (fun s ↦ enteringRate f φ s (x₂ + networkTravelDist v t - networkTravelDist v s))
      volume 0 t)
    (hx : x₁ ≤ x₂) :
    cumulFlow F₀ f φ v t x₁ ≤ cumulFlow F₀ f φ v t x₂ := by
  rw [cumulFlow_apply, cumulFlow_apply]
  refine add_le_add (hF₀ (by linarith))
    (intervalIntegral.integral_mono_on ht hint₁ hint₂ fun s hs ↦ ?_)
  exact mul_le_mul_of_nonneg_left (hφ s hs (by linarith)) (hf s hs)

private theorem continuousOn_enteringRate_along {f : ℝ → ℝ} {φ : ℝ → ℝ → ℝ} {v : ℝ → ℝ}
    {T : ℝ} (hT : 0 ≤ T) (hf_cont : ContinuousOn f (Icc 0 T))
    (hφ_cont : ContinuousOn (Function.uncurry φ) (Icc 0 T ×ˢ univ))
    (hv_cont : ContinuousOn v (Icc 0 T)) (θ : ℝ) :
    ContinuousOn (fun s ↦ enteringRate f φ s (θ - networkTravelDist v s)) (Icc 0 T) :=
  hf_cont.mul (hφ_cont.comp
    (continuousOn_id.prodMk (continuousOn_const.sub (continuousOn_networkTravelDist hT hv_cont)))
    fun _ hs ↦ ⟨hs, trivial⟩)

private theorem intervalIntegrable_enteringRate_along {f : ℝ → ℝ} {φ : ℝ → ℝ → ℝ} {v : ℝ → ℝ}
    {T a b : ℝ} (hT : 0 ≤ T) (hf_cont : ContinuousOn f (Icc 0 T))
    (hφ_cont : ContinuousOn (Function.uncurry φ) (Icc 0 T ×ˢ univ))
    (hv_cont : ContinuousOn v (Icc 0 T)) (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T) (θ : ℝ) :
    IntervalIntegrable (fun s ↦ enteringRate f φ s (θ - networkTravelDist v s)) volume a b := by
  have hc : ContinuousOn (fun s ↦ enteringRate f φ s (θ - networkTravelDist v s)) [[0, T]] := by
    rw [uIcc_of_le hT]
    exact continuousOn_enteringRate_along hT hf_cont hφ_cont hv_cont θ
  exact intervalIntegrable_subinterval hT hc.intervalIntegrable ha hb

/-- Continuous-integrand specialization of `cumulFlow_mono_space` on $[0, T]$. -/
theorem cumulFlow_mono_space_of_continuousOn {F₀ f : ℝ → ℝ} {φ : ℝ → ℝ → ℝ} {v : ℝ → ℝ}
    {T t x₁ x₂ : ℝ} (ht : 0 ≤ t) (htT : t ≤ T) (hF₀ : Monotone F₀)
    (hf_cont : ContinuousOn f (Icc 0 T)) (hf_nonneg : ∀ s ∈ Icc 0 T, 0 ≤ f s)
    (hφ_cont : ContinuousOn (Function.uncurry φ) (Icc 0 T ×ˢ univ))
    (hφ_mono : ∀ s ∈ Icc 0 T, Monotone (φ s))
    (hv_cont : ContinuousOn v (Icc 0 T)) (hx : x₁ ≤ x₂) :
    cumulFlow F₀ f φ v t x₁ ≤ cumulFlow F₀ f φ v t x₂ := by
  have hT : 0 ≤ T := ht.trans htT
  have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right htT
  exact cumulFlow_mono_space ht hF₀ (fun s hs ↦ hf_nonneg s (hsub hs))
    (fun s hs ↦ hφ_mono s (hsub hs))
    (intervalIntegrable_enteringRate_along hT hf_cont hφ_cont hv_cont
      (left_mem_Icc.mpr hT) ⟨ht, htT⟩ (x₁ + networkTravelDist v t))
    (intervalIntegrable_enteringRate_along hT hf_cont hφ_cont hv_cont
      (left_mem_Icc.mpr hT) ⟨ht, htT⟩ (x₂ + networkTravelDist v t)) hx

/-- Temporal monotonicity of $N(t, x)$: for $0 \le t_1 \le t_2 \le T$ with nonnegative speed
$v \ge 0$, monotone $F_0$, $f(s) \ge 0$, monotone $y \mapsto \phi(s, y)$, and $\phi(s, x) \ge 0$
on $[t_1, t_2]$, we have $N(t_1, x) \le N(t_2, x)$. -/
theorem cumulFlow_mono_time {F₀ f : ℝ → ℝ} {φ : ℝ → ℝ → ℝ} {v : ℝ → ℝ} {T t₁ t₂ x : ℝ}
    (hT : 0 ≤ T) (ht₁ : t₁ ∈ Icc 0 T) (ht₂ : t₂ ∈ Icc 0 T) (ht₁₂ : t₁ ≤ t₂)
    (hv_int : IntervalIntegrable v volume 0 T) (hv_nonneg : ∀ s ∈ Icc 0 T, 0 ≤ v s)
    (hF₀ : Monotone F₀) (hf_nonneg : ∀ s ∈ Icc 0 T, 0 ≤ f s)
    (hφ_mono : ∀ s ∈ Icc 0 T, Monotone (φ s))
    (hφ_nonneg : ∀ s ∈ Icc t₁ t₂, 0 ≤ φ s x)
    (hint₁ : IntervalIntegrable
      (fun s ↦ enteringRate f φ s (x + networkTravelDist v t₁ - networkTravelDist v s))
      volume 0 t₁)
    (hint₂ : IntervalIntegrable
      (fun s ↦ enteringRate f φ s (x + networkTravelDist v t₂ - networkTravelDist v s))
      volume 0 T) :
    cumulFlow F₀ f φ v t₁ x ≤ cumulFlow F₀ f φ v t₂ x := by
  have hz_mono := monotoneOn_networkTravelDist hT hv_int hv_nonneg
  have hz₁₂ : networkTravelDist v t₁ ≤ networkTravelDist v t₂ := hz_mono ht₁ ht₂ ht₁₂
  have hint₂_left := intervalIntegrable_subinterval hT hint₂ (left_mem_Icc.mpr hT) ht₁
  have hint₂_right := intervalIntegrable_subinterval hT hint₂ ht₁ ht₂
  rw [cumulFlow_apply, cumulFlow_apply,
    ← intervalIntegral.integral_add_adjacent_intervals hint₂_left hint₂_right]
  have hF₀_le : F₀ (x + networkTravelDist v t₁) ≤ F₀ (x + networkTravelDist v t₂) :=
    hF₀ (by linarith)
  have hint_le :
      (∫ s in (0 : ℝ)..t₁,
        enteringRate f φ s (x + networkTravelDist v t₁ - networkTravelDist v s)) ≤
      ∫ s in (0 : ℝ)..t₁,
        enteringRate f φ s (x + networkTravelDist v t₂ - networkTravelDist v s) :=
    intervalIntegral.integral_mono_on ht₁.1 hint₁ hint₂_left fun s hs ↦
      mul_le_mul_of_nonneg_left (hφ_mono s ⟨hs.1, hs.2.trans ht₁.2⟩ (by linarith))
        (hf_nonneg s ⟨hs.1, hs.2.trans ht₁.2⟩)
  have htail_nonneg :
      0 ≤ ∫ s in t₁..t₂,
        enteringRate f φ s (x + networkTravelDist v t₂ - networkTravelDist v s) := by
    refine intervalIntegral.integral_nonneg ht₁₂ fun s hs ↦ ?_
    have hsT : s ∈ Icc 0 T := ⟨ht₁.1.trans hs.1, hs.2.trans ht₂.2⟩
    have hzs : networkTravelDist v s ≤ networkTravelDist v t₂ := hz_mono hsT ht₂ hs.2
    exact mul_nonneg (hf_nonneg s hsT) ((hφ_nonneg s hs).trans (hφ_mono s hsT (by linarith)))
  linarith

/-- Continuous-integrand specialization of `cumulFlow_mono_time` on $[0, T]$. -/
theorem cumulFlow_mono_time_of_continuousOn {F₀ f : ℝ → ℝ} {φ : ℝ → ℝ → ℝ} {v : ℝ → ℝ}
    {T t₁ t₂ x : ℝ} (hT : 0 ≤ T) (ht₁ : t₁ ∈ Icc 0 T) (ht₂ : t₂ ∈ Icc 0 T) (ht₁₂ : t₁ ≤ t₂)
    (hv_cont : ContinuousOn v (Icc 0 T)) (hv_nonneg : ∀ s ∈ Icc 0 T, 0 ≤ v s)
    (hF₀ : Monotone F₀) (hf_cont : ContinuousOn f (Icc 0 T))
    (hf_nonneg : ∀ s ∈ Icc 0 T, 0 ≤ f s)
    (hφ_cont : ContinuousOn (Function.uncurry φ) (Icc 0 T ×ˢ univ))
    (hφ_mono : ∀ s ∈ Icc 0 T, Monotone (φ s))
    (hφ_nonneg : ∀ s ∈ Icc t₁ t₂, 0 ≤ φ s x) :
    cumulFlow F₀ f φ v t₁ x ≤ cumulFlow F₀ f φ v t₂ x := by
  have hv_u : ContinuousOn v [[0, T]] := by rwa [uIcc_of_le hT]
  exact cumulFlow_mono_time hT ht₁ ht₂ ht₁₂ hv_u.intervalIntegrable hv_nonneg hF₀ hf_nonneg
    hφ_mono hφ_nonneg
    (intervalIntegrable_enteringRate_along hT hf_cont hφ_cont hv_cont
      (left_mem_Icc.mpr hT) ht₁ (x + networkTravelDist v t₁))
    (intervalIntegrable_enteringRate_along hT hf_cont hφ_cont hv_cont
      (left_mem_Icc.mpr hT) (right_mem_Icc.mpr hT) (x + networkTravelDist v t₂))

/-- Strict spatial monotonicity of $N(t, x)$ for $t \in (0, T]$ when $F_0$ is monotone, $f > 0$ on
$(0, t)$, and $y \mapsto \phi(s, y)$ is strictly monotone on $(0, t)$. -/
theorem cumulFlow_strictMono_space {F₀ f : ℝ → ℝ} {φ : ℝ → ℝ → ℝ} {v : ℝ → ℝ}
    {T t x₁ x₂ : ℝ} (ht : 0 < t) (htT : t ≤ T) (hF₀ : Monotone F₀)
    (hf_cont : ContinuousOn f (Icc 0 T)) (hf_pos : ∀ s ∈ Ioo 0 t, 0 < f s)
    (hφ_cont : ContinuousOn (Function.uncurry φ) (Icc 0 T ×ˢ univ))
    (hφ_strict : ∀ s ∈ Ioo 0 t, StrictMono (φ s))
    (hv_cont : ContinuousOn v (Icc 0 T)) (hx : x₁ < x₂) :
    cumulFlow F₀ f φ v t x₁ < cumulFlow F₀ f φ v t x₂ := by
  have hT : 0 ≤ T := ht.le.trans htT
  have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right htT
  have hc₁ := (continuousOn_enteringRate_along hT hf_cont hφ_cont hv_cont
    (x₁ + networkTravelDist v t)).mono hsub
  have hc₂ := (continuousOn_enteringRate_along hT hf_cont hφ_cont hv_cont
    (x₂ + networkTravelDist v t)).mono hsub
  have hint₁ := intervalIntegrable_enteringRate_along hT hf_cont hφ_cont hv_cont
    (left_mem_Icc.mpr hT) ⟨ht.le, htT⟩ (x₁ + networkTravelDist v t)
  have hint₂ := intervalIntegrable_enteringRate_along hT hf_cont hφ_cont hv_cont
    (left_mem_Icc.mpr hT) ⟨ht.le, htT⟩ (x₂ + networkTravelDist v t)
  have hgt : 0 < ∫ s in (0 : ℝ)..t,
      (enteringRate f φ s (x₂ + networkTravelDist v t - networkTravelDist v s) -
        enteringRate f φ s (x₁ + networkTravelDist v t - networkTravelDist v s)) :=
    integral_pos_of_continuousOn_Ioo ht (hc₂.sub hc₁) fun s hs ↦
      sub_pos.mpr (mul_lt_mul_of_pos_left (hφ_strict s hs (by linarith)) (hf_pos s hs))
  rw [intervalIntegral.integral_sub hint₂ hint₁] at hgt
  have hF₀_le : F₀ (x₁ + networkTravelDist v t) ≤ F₀ (x₂ + networkTravelDist v t) :=
    hF₀ (by linarith)
  rw [cumulFlow_apply, cumulFlow_apply]
  linarith

/-- Strict temporal monotonicity of $N(t, x)$ on $[0, T]$ when $v \ge 0$, $F_0$ is monotone,
$f > 0$ on $(0, T)$, $y \mapsto \phi(s, y)$ is monotone, and $\phi(s, x) > 0$ on $(t_1, t_2)$. -/
theorem cumulFlow_strictMono_time {F₀ f : ℝ → ℝ} {φ : ℝ → ℝ → ℝ} {v : ℝ → ℝ}
    {T t₁ t₂ x : ℝ} (hT : 0 ≤ T) (ht₁ : t₁ ∈ Icc 0 T) (ht₂ : t₂ ∈ Icc 0 T) (ht₁₂ : t₁ < t₂)
    (hv_cont : ContinuousOn v (Icc 0 T)) (hv_nonneg : ∀ s ∈ Icc 0 T, 0 ≤ v s)
    (hF₀ : Monotone F₀) (hf_cont : ContinuousOn f (Icc 0 T))
    (hf_pos : ∀ s ∈ Ioo 0 T, 0 < f s)
    (hφ_cont : ContinuousOn (Function.uncurry φ) (Icc 0 T ×ˢ univ))
    (hφ_mono : ∀ s ∈ Icc 0 T, Monotone (φ s))
    (hφ_pos : ∀ s ∈ Ioo t₁ t₂, 0 < φ s x) :
    cumulFlow F₀ f φ v t₁ x < cumulFlow F₀ f φ v t₂ x := by
  have hTpos : 0 < T := lt_of_le_of_lt ht₁.1 (lt_of_lt_of_le ht₁₂ ht₂.2)
  have hf_nonneg : ∀ s ∈ Icc 0 T, 0 ≤ f s := fun s hs ↦ by
    have hmem : s ∈ closure (Ioo 0 T) := by rwa [closure_Ioo hTpos.ne]
    have hne : (𝓝[Ioo 0 T] s).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hmem
    exact ge_of_tendsto ((hf_cont s hs).mono Ioo_subset_Icc_self)
      (eventually_nhdsWithin_of_forall fun u hu ↦ (hf_pos u hu).le)
  have hv_u : ContinuousOn v [[0, T]] := by rwa [uIcc_of_le hT]
  have hz_mono := monotoneOn_networkTravelDist hT hv_u.intervalIntegrable hv_nonneg
  have hz₁₂ : networkTravelDist v t₁ ≤ networkTravelDist v t₂ := hz_mono ht₁ ht₂ ht₁₂.le
  have hint₁ := intervalIntegrable_enteringRate_along hT hf_cont hφ_cont hv_cont
    (left_mem_Icc.mpr hT) ht₁ (x + networkTravelDist v t₁)
  have hint₂_left := intervalIntegrable_enteringRate_along hT hf_cont hφ_cont hv_cont
    (left_mem_Icc.mpr hT) ht₁ (x + networkTravelDist v t₂)
  have hint₂_right := intervalIntegrable_enteringRate_along hT hf_cont hφ_cont hv_cont
    ht₁ ht₂ (x + networkTravelDist v t₂)
  rw [cumulFlow_apply, cumulFlow_apply,
    ← intervalIntegral.integral_add_adjacent_intervals hint₂_left hint₂_right]
  have hF₀_le : F₀ (x + networkTravelDist v t₁) ≤ F₀ (x + networkTravelDist v t₂) :=
    hF₀ (by linarith)
  have hint_le :
      (∫ s in (0 : ℝ)..t₁,
        enteringRate f φ s (x + networkTravelDist v t₁ - networkTravelDist v s)) ≤
      ∫ s in (0 : ℝ)..t₁,
        enteringRate f φ s (x + networkTravelDist v t₂ - networkTravelDist v s) :=
    intervalIntegral.integral_mono_on ht₁.1 hint₁ hint₂_left fun s hs ↦
      mul_le_mul_of_nonneg_left (hφ_mono s ⟨hs.1, hs.2.trans ht₁.2⟩ (by linarith))
        (hf_nonneg s ⟨hs.1, hs.2.trans ht₁.2⟩)
  have htail_pos :
      0 < ∫ s in t₁..t₂,
        enteringRate f φ s (x + networkTravelDist v t₂ - networkTravelDist v s) := by
    refine integral_pos_of_continuousOn_Ioo ht₁₂
      ((continuousOn_enteringRate_along hT hf_cont hφ_cont hv_cont
        (x + networkTravelDist v t₂)).mono (Icc_subset_Icc ht₁.1 ht₂.2)) fun s hs ↦ ?_
    have hsIoo : s ∈ Ioo 0 T := ⟨lt_of_le_of_lt ht₁.1 hs.1, lt_of_lt_of_le hs.2 ht₂.2⟩
    have hzs : networkTravelDist v s ≤ networkTravelDist v t₂ :=
      hz_mono (Ioo_subset_Icc_self hsIoo) ht₂ hs.2.le
    exact mul_pos (hf_pos s hsIoo)
      (lt_of_lt_of_le (hφ_pos s hs) (hφ_mono s (Ioo_subset_Icc_self hsIoo) (by linarith)))
  linarith

end SurfaceProperties

end Papers.arxiv_2505_10014

end
