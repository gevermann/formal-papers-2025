module

/- Source paper attribution (adapted work):
Patrick Maheux and Vittoria Pierfelice,
"Revisiting the Blow-up Criterion and the Maximal Existence Time for Solutions of the
Parabolic-Elliptic Keller-Segel System in 2D-Euclidean Space", arXiv:2506.19582 (v1),
https://arxiv.org/abs/2506.19582 (DOI: https://doi.org/10.1016/j.na.2025.114035).
Copyright (c) 2025–2026 Patrick Maheux and Vittoria Pierfelice.
Licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/, legal code:
https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
No endorsement by the authors is implied. -/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Data.EReal.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Order.IntermediateValue

/-!
# Blow-up Time Bounds and Solution Bounds for One-Parameter Differential Inequalities

Formalization in standard Lean axioms of the one-parameter differential inequality theory
(exit-time bounds, pointwise solution and derivative bounds, and exact sharpness) from
Patrick Maheux and Vittoria Pierfelice, *Revisiting the Blow-up Criterion and the Maximal Existence
Time for Solutions of the Parabolic-Elliptic Keller-Segel System in 2D-Euclidean Space*
(`arXiv:2506.19582v1`).

Given a strictly increasing continuous function `f : (0, +∞) → ℝ` with extended boundary limits
`-\infty ≤ f(0⁺) < 0 < f(+∞) ≤ +∞` and unique root `λ* > 0`, and a nonnegative continuous function
`V : [0, T*) → [0, +∞)` that is `C¹` on `(0, T*)` and satisfies `V'(t) ≤ f(V(t))` with
`V(0) < λ*`, we establish:
1. Existence and uniqueness of the positive root `λ*` (`existsUnique_root_of_strictMonoOn`).
2. Construction, regularity, bijection, and differentiability of the exit-time integral
   `Θ(x) = ∫_x^{v₀} (-f(s))⁻¹ ds` and its inverse `Θ⁻¹` (`thetaMap`, `thetaInv`), including the
   `C¹` ODE identity `(Θ⁻¹)' = f ∘ Θ⁻¹`.
3. Finite maximal existence time bounds `T* ≤ Θ(0) < V(0) / (-f(V(0)))` and sharp pointwise
   bounds on `V(t)` and `V'(t)` (`proposition_diffineq`,
   `proposition_diffineq_of_continuousOn_Ici`).
4. Exact sharpness, existence, uniqueness, and maximality of the equality solution `W = Θ⁻¹`
   (`remark_diffineq_sharpness`).

## Main declarations

- `Papers.«arxiv-2506.19582».existsUnique_root_of_strictMonoOn`
- `Papers.«arxiv-2506.19582».thetaMap`
- `Papers.«arxiv-2506.19582».thetaInv`
- `Papers.«arxiv-2506.19582».hasDerivAt_thetaMap`
- `Papers.«arxiv-2506.19582».hasDerivAt_thetaInv`
- `Papers.«arxiv-2506.19582».thetaMap_zero_lt_div_neg`
- `Papers.«arxiv-2506.19582».proposition_diffineq_step_a`
- `Papers.«arxiv-2506.19582».proposition_diffineq`
- `Papers.«arxiv-2506.19582».proposition_diffineq_of_continuousOn_Ici`
- `Papers.«arxiv-2506.19582».remark_diffineq_sharpness`

## Source correspondence

- `Vitt-Pat-art2-KS-Nonlinear-Arxiv.tex` (`arXiv:2506.19582v1`):
  - Section 2.3 (`\label{diff-argument}`), Proposition 2.15 (`\label{diffineq}`),
    equations `\eqref{ineqdiff}`, `\eqref{tcgeneral}`, `\eqref{thetaboundgeneral}`,
    `\eqref{boundTV(0)}`, `\eqref{weakbound}`, `\eqref{ineqnegativ}`, `\eqref{ineqtheta}`.
  - Remarks 2.16–2.19, equations `\eqref{egalit}`, `\eqref{Tmax}`, `\eqref{defit}`,
    `\eqref{deftheta}`.
-/

public section

noncomputable section

namespace Papers.arxiv_2506_19582

open Filter MeasureTheory Set Topology
open scoped ENNReal

/-! ### Unique Root of a Strictly Increasing Continuous Function on `(0, +∞)` -/

/-- A strictly increasing continuous function on `(0, +∞)` whose extended right limit at `0⁺` is
strictly negative and whose extended limit at `+∞` is strictly positive admits a unique positive
zero. -/
theorem existsUnique_root_of_strictMonoOn {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Ioi 0)) (hf_mono : StrictMonoOn f (Ioi 0))
    (hf_lim : ∃ l₀ l₁ : EReal, l₀ < 0 ∧ 0 < l₁ ∧
      Tendsto (fun x ↦ (f x : EReal)) (𝓝[>] 0) (𝓝 l₀) ∧
      Tendsto (fun x ↦ (f x : EReal)) atTop (𝓝 l₁)) :
    ∃! lamStar : ℝ, 0 < lamStar ∧ f lamStar = 0 := by
  rcases hf_lim with ⟨l₀, l₁, hl₀, hl₁, ht₀, ht₁⟩
  have hneg : ∀ᶠ x in 𝓝[>] (0 : ℝ), f x < 0 :=
    (ht₀.eventually (Iio_mem_nhds hl₀)).mono fun _ hx ↦ EReal.coe_lt_coe_iff.mp hx
  have hpos : ∀ᶠ x in atTop, (0 : ℝ) < f x :=
    (ht₁.eventually (Ioi_mem_nhds hl₁)).mono fun _ hx ↦ EReal.coe_lt_coe_iff.mp hx
  obtain ⟨a, ha_pos, ha_neg⟩ : ∃ a : ℝ, 0 < a ∧ f a < 0 :=
    (hneg.and self_mem_nhdsWithin).exists.imp fun _ h ↦ ⟨h.2, h.1⟩
  obtain ⟨b, hb_gt, hb_pos⟩ : ∃ b : ℝ, a < b ∧ 0 < f b :=
    ((eventually_gt_atTop a).and hpos).exists
  obtain ⟨lamStar, hlam_mem, hlam_zero⟩ := intermediate_value_Icc (le_of_lt hb_gt)
    (hf_cont.mono fun _ hx ↦ lt_of_lt_of_le ha_pos hx.1) ⟨le_of_lt ha_neg, le_of_lt hb_pos⟩
  have hlam_pos : 0 < lamStar := lt_of_lt_of_le ha_pos hlam_mem.1
  refine ⟨lamStar, ⟨hlam_pos, hlam_zero⟩, fun y ⟨hy_pos, hy_zero⟩ ↦ ?_⟩
  rcases lt_trichotomy y lamStar with hlt | rfl | hgt
  · exact absurd (hf_mono hy_pos hlam_pos hlt) (by rw [hy_zero, hlam_zero]; exact lt_irrefl 0)
  · rfl
  · exact absurd (hf_mono hlam_pos hy_pos hgt) (by rw [hy_zero, hlam_zero]; exact lt_irrefl 0)

/-! ### The Exit-Time Integral `Θ` and Its Inverse `Θ⁻¹` -/

/-- The exit-time integral `Θ_{v₀}(x) = ∫ s in x..v₀, (-f s)⁻¹` associated with a function `f`
and initial value `v₀`. -/
def thetaMap (f : ℝ → ℝ) (v₀ x : ℝ) : ℝ :=
  ∫ s in x..v₀, (-f s)⁻¹

/-- Definitional expansion of `thetaMap`. -/
theorem thetaMap_def (f : ℝ → ℝ) (v₀ x : ℝ) :
    thetaMap f v₀ x = ∫ s in x..v₀, (-f s)⁻¹ := by
  rfl

@[simp]
theorem thetaMap_self (f : ℝ → ℝ) (v₀ : ℝ) : thetaMap f v₀ v₀ = 0 := by
  simp [thetaMap]

/-- The inverse exit-time profile `Θ_{v₀}⁻¹(t)` on `[0, Θ_{v₀}(0)]`, defined as the inverse of
`thetaMap f v₀` on `[0, v₀]`. -/
def thetaInv (f : ℝ → ℝ) (v₀ t : ℝ) : ℝ :=
  Function.invFunOn (thetaMap f v₀) (Icc 0 v₀) t

/-- Definitional expansion of `thetaInv`. -/
theorem thetaInv_def (f : ℝ → ℝ) (v₀ t : ℝ) :
    thetaInv f v₀ t = Function.invFunOn (thetaMap f v₀) (Icc 0 v₀) t := by
  rfl

section ThetaProperties

variable {f : ℝ → ℝ} {v₀ : ℝ}
variable (hf_cont : ContinuousOn f (Ioi 0)) (hf_mono : StrictMonoOn f (Ioi 0))
variable (hv₀_pos : 0 < v₀) (hfv₀ : f v₀ < 0)

include hf_mono hv₀_pos hfv₀ in
private lemma neg_f_pos_of_Ioc {s : ℝ} (hs : s ∈ Ioc 0 v₀) : 0 < -f s := by
  linarith [hf_mono.monotoneOn hs.1 hv₀_pos hs.2]

include hf_mono hv₀_pos hfv₀ in
private lemma inv_neg_f_le_at_top {s : ℝ} (hs : s ∈ Ioc 0 v₀) : (-f s)⁻¹ ≤ (-f v₀)⁻¹ :=
  inv_anti₀ (by linarith) (by linarith [hf_mono.monotoneOn hs.1 hv₀_pos hs.2])

include hf_cont hf_mono hv₀_pos hfv₀ in
private lemma integrableOn_inv_neg_f_Ioc : IntegrableOn (fun s ↦ (-f s)⁻¹) (Ioc 0 v₀) volume := by
  have hcont_Ioc : ContinuousOn (fun s ↦ (-f s)⁻¹) (Ioc 0 v₀) :=
    (hf_cont.mono fun _ (hs : _ ∈ Ioc 0 v₀) ↦ hs.1).neg.inv₀ fun _ hs ↦
      ne_of_gt (neg_f_pos_of_Ioc hf_mono hv₀_pos hfv₀ hs)
  refine ⟨hcont_Ioc.aestronglyMeasurable measurableSet_Ioc,
    .restrict_of_bounded (C := (-f v₀)⁻¹) measure_Ioc_lt_top ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  rw [Real.norm_of_nonneg (le_of_lt (inv_pos.mpr (neg_f_pos_of_Ioc hf_mono hv₀_pos hfv₀ hs)))]
  exact inv_neg_f_le_at_top hf_mono hv₀_pos hfv₀ hs

include hf_cont hf_mono hv₀_pos hfv₀ in
/-- On `[0, v₀]`, the integrand `s ↦ (-f s)⁻¹` is interval integrable between any two points of
`[0, v₀]`, even when `f(0⁺) = -∞`. -/
theorem intervalIntegrable_inv_neg_f {a b : ℝ} (ha : a ∈ Icc 0 v₀) (hb : b ∈ Icc 0 v₀) :
    IntervalIntegrable (fun s ↦ (-f s)⁻¹) volume a b := by
  refine (intervalIntegrable_iff (f := fun s ↦ (-f s)⁻¹) (μ := volume) (a := a) (b := b)).mpr
    ((integrableOn_inv_neg_f_Ioc hf_cont hf_mono hv₀_pos hfv₀).mono_set fun s hs ↦ ?_)
  rcases mem_uIoc.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨lt_of_le_of_lt ha.1 h1, le_trans h2 hb.2⟩
  · exact ⟨lt_of_le_of_lt hb.1 h1, le_trans h2 ha.2⟩

include hf_cont hf_mono hv₀_pos hfv₀ in
/-- `thetaMap f v₀` is strictly antitone on `[0, v₀]`. -/
theorem strictAntiOn_thetaMap : StrictAntiOn (thetaMap f v₀) (Icc 0 v₀) := by
  intro x hx y hy hxy
  rw [thetaMap_def, thetaMap_def]
  have hint_xy := intervalIntegrable_inv_neg_f hf_cont hf_mono hv₀_pos hfv₀ hx hy
  have hint_yv := intervalIntegrable_inv_neg_f hf_cont hf_mono hv₀_pos hfv₀ hy
    ⟨le_of_lt hv₀_pos, le_rfl⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals hint_xy hint_yv]
  have hm_mem : (x + y) / 2 ∈ Icc 0 v₀ := ⟨by linarith [hx.1], by linarith [hy.2]⟩
  have hm_pos : 0 < (x + y) / 2 := by linarith [hx.1]
  have hint_xm := intervalIntegrable_inv_neg_f hf_cont hf_mono hv₀_pos hfv₀ hx hm_mem
  have hint_my := intervalIntegrable_inv_neg_f hf_cont hf_mono hv₀_pos hfv₀ hm_mem hy
  have h1 : 0 ≤ ∫ s in x..(x + y) / 2, (-f s)⁻¹ := by
    rw [← show ∫ _ in x..(x + y) / 2, (0 : ℝ) = 0 by simp]
    exact intervalIntegral.integral_mono_on_of_le_Ioo (by linarith) intervalIntegrable_const
      hint_xm fun _ hs ↦ le_of_lt (inv_pos.mpr (neg_f_pos_of_Ioc hf_mono hv₀_pos hfv₀
        ⟨lt_of_le_of_lt hx.1 hs.1, le_trans (le_of_lt hs.2) hm_mem.2⟩))
  have h2 : 0 < ∫ s in (x + y) / 2..y, (-f s)⁻¹ :=
    intervalIntegral.integral_pos (by linarith)
      ((hf_cont.mono fun _ (hs : _ ∈ Icc ((x + y) / 2) y) ↦ lt_of_lt_of_le hm_pos hs.1).neg.inv₀
        fun _ hs ↦ ne_of_gt (neg_f_pos_of_Ioc hf_mono hv₀_pos hfv₀
          ⟨lt_of_lt_of_le hm_pos hs.1, le_trans hs.2 hy.2⟩))
      (fun _ hs ↦ le_of_lt (inv_pos.mpr (neg_f_pos_of_Ioc hf_mono hv₀_pos hfv₀
        ⟨lt_trans hm_pos hs.1, le_trans hs.2 hy.2⟩)))
      ⟨y, ⟨by linarith, le_rfl⟩,
        inv_pos.mpr (neg_f_pos_of_Ioc hf_mono hv₀_pos hfv₀ ⟨lt_of_le_of_lt hx.1 hxy, hy.2⟩)⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals hint_xm hint_my]
  linarith

include hf_cont hf_mono hv₀_pos hfv₀ in
/-- `thetaMap f v₀ 0` is strictly positive whenever `0 < v₀` and `f v₀ < 0`. -/
theorem thetaMap_zero_pos : 0 < thetaMap f v₀ 0 := by
  simpa using strictAntiOn_thetaMap hf_cont hf_mono hv₀_pos hfv₀
    ⟨le_rfl, le_of_lt hv₀_pos⟩ ⟨le_of_lt hv₀_pos, le_rfl⟩ hv₀_pos

include hf_cont hf_mono hv₀_pos hfv₀ in
/-- `thetaMap f v₀` is continuous on `[0, v₀]`. -/
theorem continuousOn_thetaMap : ContinuousOn (thetaMap f v₀) (Icc 0 v₀) := by
  have hint_uIcc : IntegrableOn (fun s ↦ (-f s)⁻¹) (uIcc 0 v₀) volume := by
    rw [uIcc_of_le (le_of_lt hv₀_pos)]
    exact (integrableOn_Icc_iff_integrableOn_Ioc (μ := volume)).mpr
      (integrableOn_inv_neg_f_Ioc hf_cont hf_mono hv₀_pos hfv₀)
  have hcont := intervalIntegral.continuousOn_primitive_interval_left hint_uIcc
  rw [uIcc_of_le (le_of_lt hv₀_pos)] at hcont
  exact hcont.congr fun x _ ↦ thetaMap_def f v₀ x

include hf_cont hf_mono hv₀_pos hfv₀ in
/-- For every `x ∈ (0, v₀)`, `thetaMap f v₀` has derivative `(f x)⁻¹` at `x`. -/
theorem hasDerivAt_thetaMap {x : ℝ} (hx : x ∈ Ioo 0 v₀) :
    HasDerivAt (thetaMap f v₀) (f x)⁻¹ x := by
  have hint := intervalIntegrable_inv_neg_f hf_cont hf_mono hv₀_pos hfv₀
    ⟨le_of_lt hx.1, le_of_lt hx.2⟩ ⟨le_of_lt hv₀_pos, le_rfl⟩
  have hcont_g : ContinuousOn (fun s ↦ (-f s)⁻¹) (Ioo 0 v₀) :=
    (hf_cont.mono fun _ (hs : _ ∈ Ioo 0 v₀) ↦ hs.1).neg.inv₀ fun _ hs ↦
      ne_of_gt (neg_f_pos_of_Ioc hf_mono hv₀_pos hfv₀ ⟨hs.1, le_of_lt hs.2⟩)
  have hderiv := intervalIntegral.integral_hasDerivAt_left hint
    (hcont_g.stronglyMeasurableAtFilter isOpen_Ioo x hx)
    (hcont_g.continuousAt (isOpen_Ioo.mem_nhds hx))
  rw [show -(-f x)⁻¹ = (f x)⁻¹ by rw [inv_neg, neg_neg]] at hderiv
  exact hderiv.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ thetaMap_def f v₀ u)

include hf_cont hf_mono hv₀_pos hfv₀ in
/-- `thetaMap f v₀` is a bijection from `[0, v₀]` onto `[0, Θ_{v₀}(0)]`. -/
theorem bijOn_thetaMap : BijOn (thetaMap f v₀) (Icc 0 v₀) (Icc 0 (thetaMap f v₀ 0)) := by
  have hanti := strictAntiOn_thetaMap hf_cont hf_mono hv₀_pos hfv₀
  refine ⟨fun x hx ↦ ?_, hanti.injOn, fun t ht ↦ ?_⟩
  · have h1 := hanti.antitoneOn hx ⟨le_of_lt hv₀_pos, le_rfl⟩ hx.2
    rw [thetaMap_self] at h1
    exact ⟨h1, hanti.antitoneOn ⟨le_rfl, le_of_lt hv₀_pos⟩ hx hx.1⟩
  · exact intermediate_value_Icc' (le_of_lt hv₀_pos)
      (continuousOn_thetaMap hf_cont hf_mono hv₀_pos hfv₀) (by simpa only [thetaMap_self] using ht)

include hf_cont hf_mono hv₀_pos hfv₀ in
/-- `thetaInv f v₀` maps `[0, Θ_{v₀}(0)]` into `[0, v₀]`. -/
theorem thetaInv_mem_Icc {t : ℝ} (ht : t ∈ Icc 0 (thetaMap f v₀ 0)) :
    thetaInv f v₀ t ∈ Icc 0 v₀ := by
  rw [thetaInv_def]
  exact Function.invFunOn_mem ((bijOn_thetaMap hf_cont hf_mono hv₀_pos hfv₀).surjOn ht)

include hf_cont hf_mono hv₀_pos hfv₀ in
/-- Right-inverse identity `Θ_{v₀}(Θ_{v₀}⁻¹(t)) = t` for `t ∈ [0, Θ_{v₀}(0)]`. -/
theorem thetaMap_thetaInv {t : ℝ} (ht : t ∈ Icc 0 (thetaMap f v₀ 0)) :
    thetaMap f v₀ (thetaInv f v₀ t) = t := by
  rw [thetaInv_def]
  exact (bijOn_thetaMap hf_cont hf_mono hv₀_pos hfv₀).invOn_invFunOn.2 ht

include hf_cont hf_mono hv₀_pos hfv₀ in
/-- Left-inverse identity `Θ_{v₀}⁻¹(Θ_{v₀}(x)) = x` for `x ∈ [0, v₀]`. -/
theorem thetaInv_thetaMap {x : ℝ} (hx : x ∈ Icc 0 v₀) :
    thetaInv f v₀ (thetaMap f v₀ x) = x := by
  rw [thetaInv_def]
  exact (bijOn_thetaMap hf_cont hf_mono hv₀_pos hfv₀).invOn_invFunOn.1 hx

include hf_cont hf_mono hv₀_pos hfv₀ in
/-- Value of `thetaInv f v₀` at `t = 0`: `Θ_{v₀}⁻¹(0) = v₀`. -/
theorem thetaInv_zero : thetaInv f v₀ 0 = v₀ := by
  simpa only [thetaMap_self] using
    thetaInv_thetaMap hf_cont hf_mono hv₀_pos hfv₀ ⟨le_of_lt hv₀_pos, le_rfl⟩

include hf_cont hf_mono hv₀_pos hfv₀ in
/-- Value of `thetaInv f v₀` at the exit time `Θ_{v₀}(0)`: `Θ_{v₀}⁻¹(Θ_{v₀}(0)) = 0`. -/
theorem thetaInv_thetaMap_zero : thetaInv f v₀ (thetaMap f v₀ 0) = 0 :=
  thetaInv_thetaMap hf_cont hf_mono hv₀_pos hfv₀ ⟨le_rfl, le_of_lt hv₀_pos⟩

include hf_cont hf_mono hv₀_pos hfv₀ in
/-- `thetaInv f v₀` is strictly antitone on `[0, Θ_{v₀}(0)]`. -/
theorem strictAntiOn_thetaInv : StrictAntiOn (thetaInv f v₀) (Icc 0 (thetaMap f v₀ 0)) := by
  intro t₁ ht₁ t₂ ht₂ hlt
  by_contra hle
  push Not at hle
  have hcmp := (strictAntiOn_thetaMap hf_cont hf_mono hv₀_pos hfv₀).antitoneOn
    (thetaInv_mem_Icc hf_cont hf_mono hv₀_pos hfv₀ ht₁)
    (thetaInv_mem_Icc hf_cont hf_mono hv₀_pos hfv₀ ht₂) hle
  rw [thetaMap_thetaInv hf_cont hf_mono hv₀_pos hfv₀ ht₁,
      thetaMap_thetaInv hf_cont hf_mono hv₀_pos hfv₀ ht₂] at hcmp
  linarith

include hf_cont hf_mono hv₀_pos hfv₀ in
/-- For `t ∈ (0, Θ_{v₀}(0))`, `thetaInv f v₀ t ∈ (0, v₀)`. -/
theorem thetaInv_mem_Ioo {t : ℝ} (ht : t ∈ Ioo 0 (thetaMap f v₀ 0)) :
    thetaInv f v₀ t ∈ Ioo 0 v₀ := by
  have hanti := strictAntiOn_thetaInv hf_cont hf_mono hv₀_pos hfv₀
  have hT_pos := thetaMap_zero_pos hf_cont hf_mono hv₀_pos hfv₀
  have hlow := hanti (Ioo_subset_Icc_self ht) ⟨le_of_lt hT_pos, le_rfl⟩ ht.2
  have hhigh := hanti ⟨le_rfl, le_of_lt hT_pos⟩ (Ioo_subset_Icc_self ht) ht.1
  rw [thetaInv_thetaMap_zero hf_cont hf_mono hv₀_pos hfv₀] at hlow
  rw [thetaInv_zero hf_cont hf_mono hv₀_pos hfv₀] at hhigh
  exact ⟨hlow, hhigh⟩

include hf_cont hf_mono hv₀_pos hfv₀ in
/-- `thetaInv f v₀` is continuous on `[0, Θ_{v₀}(0)]`. -/
theorem continuousOn_thetaInv : ContinuousOn (thetaInv f v₀) (Icc 0 (thetaMap f v₀ 0)) := by
  have hbij := bijOn_thetaMap hf_cont hf_mono hv₀_pos hfv₀
  have heq : Continuous (hbij.equiv (thetaMap f v₀)) :=
    (continuousOn_iff_continuous_domRestrict.mp
      (continuousOn_thetaMap hf_cont hf_mono hv₀_pos hfv₀)).codRestrict fun x ↦ hbij.mapsTo x.2
  have : CompactSpace (Icc (0 : ℝ) v₀) := isCompact_iff_compactSpace.mp isCompact_Icc
  let hhomeo := heq.homeoOfEquivCompactToT2
  have hEq : (fun y : Icc 0 (thetaMap f v₀ 0) ↦ ((hhomeo.symm y : Icc 0 v₀) : ℝ)) =
      (Icc 0 (thetaMap f v₀ 0)).domRestrict (thetaInv f v₀) := by
    funext ⟨t, ht⟩
    have h1 : thetaMap f v₀ ((hhomeo.symm ⟨t, ht⟩ : Icc 0 v₀) : ℝ) = t :=
      congrArg Subtype.val (hhomeo.apply_symm_apply ⟨t, ht⟩)
    have h2 := thetaInv_thetaMap hf_cont hf_mono hv₀_pos hfv₀ (hhomeo.symm ⟨t, ht⟩).2
    rw [h1] at h2
    exact h2.symm
  rw [continuousOn_iff_continuous_domRestrict, ← hEq]
  exact continuous_subtype_val.comp hhomeo.symm.continuous

include hf_cont hf_mono hv₀_pos hfv₀ in
/-- For `t ∈ (0, Θ_{v₀}(0))`, `thetaInv f v₀` satisfies `(Θ_{v₀}⁻¹)'(t) = f(Θ_{v₀}⁻¹(t))`. -/
theorem hasDerivAt_thetaInv {t : ℝ} (ht : t ∈ Ioo 0 (thetaMap f v₀ 0)) :
    HasDerivAt (thetaInv f v₀) (f (thetaInv f v₀ t)) t := by
  have hmem_x := thetaInv_mem_Ioo hf_cont hf_mono hv₀_pos hfv₀ ht
  have hfx_ne : (f (thetaInv f v₀ t))⁻¹ ≠ 0 := by
    have hpos := neg_f_pos_of_Ioc hf_mono hv₀_pos hfv₀ ⟨hmem_x.1, le_of_lt hmem_x.2⟩
    exact inv_ne_zero (ne_of_lt (by linarith))
  have hcontAt : ContinuousAt (thetaInv f v₀) t :=
    (continuousOn_thetaInv hf_cont hf_mono hv₀_pos hfv₀).continuousAt
      (Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht) Ioo_subset_Icc_self)
  have hleft_inv : ∀ᶠ s in 𝓝 t, thetaMap f v₀ (thetaInv f v₀ s) = s := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    exact thetaMap_thetaInv hf_cont hf_mono hv₀_pos hfv₀ (Ioo_subset_Icc_self hs)
  simpa only [inv_inv] using
    (hasDerivAt_thetaMap hf_cont hf_mono hv₀_pos hfv₀ hmem_x).of_local_left_inverse
      hcontAt hfx_ne hleft_inv

include hf_cont hf_mono hv₀_pos hfv₀ in
/-- `thetaInv f v₀` is `C¹` on `(0, Θ_{v₀}(0))`. -/
theorem contDiffOn_thetaInv : ContDiffOn ℝ 1 (thetaInv f v₀) (Ioo 0 (thetaMap f v₀ 0)) := by
  rw [show (1 : WithTop ℕ∞) = (0 : WithTop ℕ∞) + 1 from rfl,
    contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
  refine ⟨fun t ht ↦ (hasDerivAt_thetaInv hf_cont hf_mono hv₀_pos hfv₀
      ht).differentiableAt.differentiableWithinAt, by simp, ?_⟩
  rw [contDiffOn_zero]
  refine ContinuousOn.congr (hf_cont.comp
      ((continuousOn_thetaInv hf_cont hf_mono hv₀_pos hfv₀).mono Ioo_subset_Icc_self)
      fun t ht ↦ (thetaInv_mem_Ioo hf_cont hf_mono hv₀_pos hfv₀ ht).1)
    fun t ht ↦ (hasDerivAt_thetaInv hf_cont hf_mono hv₀_pos hfv₀ ht).deriv

include hf_cont hf_mono hv₀_pos hfv₀ in
/-- Strict elementary exit-time bound `Θ_{v₀}(0) < v₀ / (-f(v₀))` whenever `0 < v₀` and
`f(v₀) < 0`. -/
theorem thetaMap_zero_lt_div_neg : thetaMap f v₀ 0 < v₀ / (-f v₀) := by
  rw [thetaMap_def]
  have hdiv : v₀ / (-f v₀) = ∫ _ in (0 : ℝ)..v₀, (-f v₀)⁻¹ := by
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, div_eq_mul_inv]
  rw [hdiv]
  have hm_pos : 0 < v₀ / 2 := by linarith
  have hm_lt : v₀ / 2 < v₀ := by linarith
  have hm_mem : v₀ / 2 ∈ Icc 0 v₀ := ⟨le_of_lt hm_pos, le_of_lt hm_lt⟩
  have hint_0m := intervalIntegrable_inv_neg_f hf_cont hf_mono hv₀_pos hfv₀
    ⟨le_rfl, le_of_lt hv₀_pos⟩ hm_mem
  have hint_mv := intervalIntegrable_inv_neg_f hf_cont hf_mono hv₀_pos hfv₀
    hm_mem ⟨le_of_lt hv₀_pos, le_rfl⟩
  have hsplit_lhs : ∫ s in (0 : ℝ)..v₀, (-f s)⁻¹ =
      (∫ s in (0 : ℝ)..v₀ / 2, (-f s)⁻¹) + ∫ s in v₀ / 2..v₀, (-f s)⁻¹ :=
    (intervalIntegral.integral_add_adjacent_intervals hint_0m hint_mv).symm
  have hsplit_rhs : ∫ _ in (0 : ℝ)..v₀, (-f v₀)⁻¹ =
      (∫ _ in (0 : ℝ)..v₀ / 2, (-f v₀)⁻¹) + ∫ _ in v₀ / 2..v₀, (-f v₀)⁻¹ :=
    (intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_const (c := (-f v₀)⁻¹)) intervalIntegrable_const).symm
  rw [hsplit_lhs, hsplit_rhs]
  have h1 : ∫ s in (0 : ℝ)..v₀ / 2, (-f s)⁻¹ ≤ ∫ _ in (0 : ℝ)..v₀ / 2, (-f v₀)⁻¹ :=
    intervalIntegral.integral_mono_on_of_le_Ioo (le_of_lt hm_pos) hint_0m
      intervalIntegrable_const fun _ hs ↦
        inv_neg_f_le_at_top hf_mono hv₀_pos hfv₀ ⟨hs.1, le_trans (le_of_lt hs.2) (le_of_lt hm_lt)⟩
  have hpos_diff : 0 < ∫ s in v₀ / 2..v₀, ((-f v₀)⁻¹ - (-f s)⁻¹) :=
    intervalIntegral.integral_pos hm_lt
      (continuousOn_const.sub
        ((hf_cont.mono fun _ (hs : _ ∈ Icc (v₀ / 2) v₀) ↦ lt_of_lt_of_le hm_pos hs.1).neg.inv₀
          fun _ hs ↦ ne_of_gt (neg_f_pos_of_Ioc hf_mono hv₀_pos hfv₀
            ⟨lt_of_lt_of_le hm_pos hs.1, hs.2⟩)))
      (fun _ hs ↦ sub_nonneg.mpr
        (inv_neg_f_le_at_top hf_mono hv₀_pos hfv₀ ⟨lt_trans hm_pos hs.1, hs.2⟩))
      ⟨v₀ / 2, ⟨le_rfl, le_of_lt hm_lt⟩, sub_pos.mpr
        (inv_strictAnti₀ (neg_pos.mpr hfv₀) (neg_lt_neg (hf_mono hm_pos hv₀_pos hm_lt)))⟩
  rw [intervalIntegral.integral_sub intervalIntegrable_const hint_mv] at hpos_diff
  exact add_lt_add_of_le_of_lt h1 (sub_pos.mp hpos_diff)

end ThetaProperties

/-! ### Blow-up Time Bounds and Solution Bounds for One-Parameter Differential Inequalities -/

section PropositionDiffIneq

private lemma eventually_le_of_lt_continuousOn {V : ℝ → ℝ} {T : ℝ≥0∞} {a M : ℝ}
    (hV_cont : ContinuousOn V {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < T})
    (ha0 : 0 ≤ a) (haT : ENNReal.ofReal a < T) (hVa : V a < M) :
    ∃ δ > 0, ENNReal.ofReal (a + δ) ≤ T ∧ ∀ t ∈ Ico a (a + δ), V t ≤ M := by
  have hev : ∀ᶠ t in 𝓝[{t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < T}] a, V t < M :=
    (hV_cont a ⟨ha0, haT⟩).eventually (Iio_mem_nhds hVa)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  rcases hev with ⟨ε, hε_pos, hε⟩
  have hgap : ∃ δ₁ > 0, ENNReal.ofReal (a + δ₁) < T := by
    rcases eq_or_ne T ⊤ with rfl | hT_ne
    · exact ⟨1, one_pos, ENNReal.ofReal_lt_top⟩
    · have hT_real_pos : 0 < T.toReal :=
        ENNReal.toReal_pos (ne_of_gt (lt_of_le_of_lt zero_le haT)) hT_ne
      have ha_lt : a < T.toReal := by
        rw [← ENNReal.ofReal_lt_ofReal_iff hT_real_pos, ENNReal.ofReal_toReal hT_ne]
        exact haT
      let δ₁ : ℝ := (T.toReal - a) / 2
      refine ⟨δ₁, by dsimp only [δ₁]; linarith, ?_⟩
      rw [← ENNReal.ofReal_toReal hT_ne]
      exact (ENNReal.ofReal_lt_ofReal_iff hT_real_pos).mpr (by dsimp only [δ₁]; linarith)
  rcases hgap with ⟨δ₁, hδ₁_pos, hδ₁_lt⟩
  let δ : ℝ := min (ε / 2) δ₁
  refine ⟨δ, lt_min (half_pos hε_pos) hδ₁_pos,
    le_trans (ENNReal.ofReal_le_ofReal (by linarith [min_le_right (ε / 2) δ₁])) (le_of_lt hδ₁_lt),
    fun t ht ↦ le_of_lt (hε ?_ ⟨le_trans ha0 ht.1, lt_of_le_of_lt
      (ENNReal.ofReal_le_ofReal (by linarith [ht.2, min_le_right (ε / 2) δ₁])) hδ₁_lt⟩)⟩
  rw [Real.dist_eq, abs_of_nonneg (by linarith [ht.1])]
  linarith [ht.2, min_le_left (ε / 2) δ₁]

private lemma antitoneOn_Ico_of_deriv_nonpos {V : ℝ → ℝ} {T : ℝ≥0∞} {b : ℝ}
    (hV_cont : ContinuousOn V {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < T})
    (hV_c1 : ContDiffOn ℝ 1 V {t : ℝ | 0 < t ∧ ENNReal.ofReal t < T})
    (hb_pos : 0 < b) (hb_le : ENNReal.ofReal b ≤ T)
    (hderiv : ∀ t, 0 < t → t < b → deriv V t ≤ 0) : AntitoneOn V (Ico 0 b) :=
  antitoneOn_of_deriv_nonpos (convex_Ico 0 b)
    (hV_cont.mono fun _ ht ↦
      ⟨ht.1, lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff hb_pos).mpr ht.2) hb_le⟩)
    (by
      rw [interior_Ico]
      exact (hV_c1.differentiableOn one_ne_zero).mono fun _ ht ↦
        ⟨ht.1, lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff hb_pos).mpr ht.2) hb_le⟩)
    (by rw [interior_Ico]; exact fun t ht ↦ hderiv t ht.1 ht.2)

private lemma hasDerivAt_of_contDiffOn {V : ℝ → ℝ} {T : ℝ≥0∞} {s : ℝ}
    (hV_c1 : ContDiffOn ℝ 1 V {u : ℝ | 0 < u ∧ ENNReal.ofReal u < T})
    (hs_pos : 0 < s) (hs_T : ENNReal.ofReal s < T) : HasDerivAt V (deriv V s) s :=
  ((hV_c1.differentiableOn one_ne_zero s ⟨hs_pos, hs_T⟩).differentiableAt
    ((isOpen_Ioi.inter (isOpen_Iio.preimage ENNReal.continuous_ofReal)).mem_nhds
      ⟨hs_pos, hs_T⟩)).hasDerivAt

private lemma le_lamStar_on_Ico_of_deriv_le {f V : ℝ → ℝ} {T : ℝ≥0∞} {lamStar : ℝ} {D : Set ℝ}
    (hf_mono : StrictMonoOn f D) (hlam_mem : lamStar ∈ D) (hlam_zero : f lamStar = 0)
    (hV_cont : ContinuousOn V {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < T})
    (hV_c1 : ContDiffOn ℝ 1 V {t : ℝ | 0 < t ∧ ENNReal.ofReal t < T})
    (hV_mem : ∀ t, 0 < t → ENNReal.ofReal t < T → V t ∈ D) (hV0_lt : V 0 < lamStar)
    (hV_ineq : ∀ t, 0 < t → ENNReal.ofReal t < T → deriv V t ≤ f (V t)) :
    (∀ t, 0 ≤ t → ENNReal.ofReal t < T → V t ≤ lamStar) ∧
    (∀ t, 0 ≤ t → ENNReal.ofReal t < T → V t ≤ V 0) := by
  rcases eq_zero_or_pos T with rfl | hT_pos
  · exact ⟨fun _ _ ht ↦ absurd ht not_lt_zero, fun _ _ ht ↦ absurd ht not_lt_zero⟩
  let F : Set ℝ≥0∞ :=
    {t' : ℝ≥0∞ | 0 < t' ∧ t' ≤ T ∧ ∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < t' → V t ≤ lamStar}
  obtain ⟨δ₀, hδ₀_pos, hδ₀_le, hδ₀_bound⟩ :=
    eventually_le_of_lt_continuousOn hV_cont le_rfl (by simpa using hT_pos) hV0_lt
  rw [zero_add] at hδ₀_le hδ₀_bound
  have hF_nonempty : ENNReal.ofReal δ₀ ∈ F :=
    ⟨ENNReal.ofReal_pos.mpr hδ₀_pos, hδ₀_le, fun t ht0 ht_lt ↦
      hδ₀_bound t ⟨ht0, (ENNReal.ofReal_lt_ofReal_iff hδ₀_pos).mp ht_lt⟩⟩
  let T₀ : ℝ≥0∞ := sSup F
  have hT₀_pos : 0 < T₀ := lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hδ₀_pos) (le_sSup hF_nonempty)
  have hT₀_le : T₀ ≤ T := sSup_le fun _ ht' ↦ ht'.2.1
  have hT₀_mem : T₀ ∈ F := ⟨hT₀_pos, hT₀_le, fun t ht0 ht_lt ↦ by
    obtain ⟨t', ht'_mem, ht_lt'⟩ := lt_sSup_iff.mp ht_lt
    exact ht'_mem.2.2 t ht0 ht_lt'⟩
  have hT₀_eq : T₀ = T := by
    by_contra hne
    have hT₀_lt : T₀ < T := lt_of_le_of_ne hT₀_le hne
    have hT₀_ne_top : T₀ ≠ ⊤ := ne_top_of_lt hT₀_lt
    let t₀ : ℝ := T₀.toReal
    have ht₀_pos : 0 < t₀ := ENNReal.toReal_pos (ne_of_gt hT₀_pos) hT₀_ne_top
    have ht₀_eq : ENNReal.ofReal t₀ = T₀ := ENNReal.ofReal_toReal hT₀_ne_top
    have hanti_t₀ : AntitoneOn V (Ico 0 t₀) :=
      antitoneOn_Ico_of_deriv_nonpos hV_cont hV_c1 ht₀_pos (ht₀_eq ▸ hT₀_le) fun t ht₁ ht₂ ↦ by
        have ht_T₀ := ht₀_eq ▸ (ENNReal.ofReal_lt_ofReal_iff ht₀_pos).mpr ht₂
        have ht_T := lt_trans ht_T₀ hT₀_lt
        have hf_le := hf_mono.monotoneOn (hV_mem t ht₁ ht_T) hlam_mem
          (hT₀_mem.2.2 t (le_of_lt ht₁) ht_T₀)
        linarith [hV_ineq t ht₁ ht_T]
    have hVt₀_le_V0 : V t₀ ≤ V 0 := by
      have htend : Tendsto V (𝓝[<] t₀) (𝓝 (V t₀)) := by
        refine ((hV_cont t₀ ⟨le_of_lt ht₀_pos, ht₀_eq ▸ hT₀_lt⟩).tendsto).mono_left ?_
        rw [nhdsWithin_le_iff]
        exact Filter.mem_of_superset (Ioo_mem_nhdsLT ht₀_pos) fun _ ht ↦
          ⟨le_of_lt ht.1,
            lt_trans (ht₀_eq ▸ (ENNReal.ofReal_lt_ofReal_iff ht₀_pos).mpr ht.2) hT₀_lt⟩
      refine le_of_tendsto htend ?_
      filter_upwards [Ioo_mem_nhdsLT ht₀_pos] with t ht
      exact hanti_t₀ ⟨le_rfl, ht₀_pos⟩ ⟨le_of_lt ht.1, ht.2⟩ (le_of_lt ht.1)
    obtain ⟨δ₁, hδ₁_pos, hδ₁_le, hδ₁_bound⟩ :=
      eventually_le_of_lt_continuousOn hV_cont (le_of_lt ht₀_pos) (ht₀_eq ▸ hT₀_lt)
        (lt_of_le_of_lt hVt₀_le_V0 hV0_lt)
    have hT₁_mem : ENNReal.ofReal (t₀ + δ₁) ∈ F := by
      refine ⟨ENNReal.ofReal_pos.mpr (by linarith), hδ₁_le, fun t ht0 ht_lt ↦ ?_⟩
      by_cases hlt : t < t₀
      · exact hT₀_mem.2.2 t ht0 (ht₀_eq ▸ (ENNReal.ofReal_lt_ofReal_iff ht₀_pos).mpr hlt)
      · push Not at hlt
        exact hδ₁_bound t ⟨hlt, (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mp ht_lt⟩
    have hT₀_lt_T₁ : T₀ < ENNReal.ofReal (t₀ + δ₁) := by
      rw [← ht₀_eq]
      exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
    exact not_lt_of_ge (le_sSup hT₁_mem) hT₀_lt_T₁
  have hV_le_lam : ∀ t, 0 ≤ t → ENNReal.ofReal t < T → V t ≤ lamStar := fun t ht0 htT ↦
    hT₀_mem.2.2 t ht0 (hT₀_eq.symm ▸ htT)
  refine ⟨hV_le_lam, fun t ht0 htT ↦ ?_⟩
  rcases eq_or_lt_of_le ht0 with rfl | ht_pos
  · exact le_rfl
  · obtain ⟨δ, hδ_pos, hδ_le, _⟩ :=
      eventually_le_of_lt_continuousOn hV_cont ht0 htT (lt_add_one (V t))
    have hanti := antitoneOn_Ico_of_deriv_nonpos hV_cont hV_c1 (by linarith) hδ_le
      fun s hs₁ hs₂ ↦ by
      have hs_T := lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hs₂) hδ_le
      have hf_le := hf_mono.monotoneOn (hV_mem s hs₁ hs_T) hlam_mem
        (hV_le_lam s (le_of_lt hs₁) hs_T)
      linarith [hV_ineq s hs₁ hs_T]
    exact hanti ⟨le_rfl, by linarith⟩ ⟨le_of_lt ht_pos, by linarith⟩ (le_of_lt ht_pos)

/-- If `V(0) < λ*` and `V'(t) ≤ f(V(t))` on `(0, T*)` with `f` strictly increasing on `(0, +∞)`
and `f(λ*) = 0`, then `V(t) ≤ V(0) < λ*`, `f(V(t)) < 0`, and `V'(t) < 0` on `(0, T*)`, and `V` is
strictly decreasing on `[0, T*)`. -/
theorem proposition_diffineq_step_a {f V : ℝ → ℝ} {T : ℝ≥0∞} {lamStar : ℝ}
    (hf_mono : StrictMonoOn f (Ioi 0)) (hlam_pos : 0 < lamStar) (hlam_zero : f lamStar = 0)
    (hV_cont : ContinuousOn V {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < T})
    (hV_c1 : ContDiffOn ℝ 1 V {t : ℝ | 0 < t ∧ ENNReal.ofReal t < T})
    (hV_pos : ∀ t, 0 < t → ENNReal.ofReal t < T → 0 < V t) (hV0_lt : V 0 < lamStar)
    (hV_ineq : ∀ t, 0 < t → ENNReal.ofReal t < T → deriv V t ≤ f (V t)) :
    (∀ t, 0 ≤ t → ENNReal.ofReal t < T → V t ≤ V 0) ∧
    (∀ t, 0 < t → ENNReal.ofReal t < T → f (V t) < 0 ∧ deriv V t < 0) ∧
    StrictAntiOn V {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < T} := by
  have ⟨_, hV_le_V0⟩ := le_lamStar_on_Ico_of_deriv_le hf_mono hlam_pos hlam_zero hV_cont hV_c1
    hV_pos hV0_lt hV_ineq
  have hf_neg : ∀ t, 0 < t → ENNReal.ofReal t < T → f (V t) < 0 ∧ deriv V t < 0 := by
    intro t ht_pos htT
    have hf_lt : f (V t) < 0 := by
      linarith [hf_mono (hV_pos t ht_pos htT) hlam_pos
        (lt_of_le_of_lt (hV_le_V0 t (le_of_lt ht_pos) htT) hV0_lt)]
    exact ⟨hf_lt, lt_of_le_of_lt (hV_ineq t ht_pos htT) hf_lt⟩
  refine ⟨hV_le_V0, hf_neg, fun t₁ ht₁ t₂ ht₂ hlt ↦ ?_⟩
  have ht₂_pos : 0 < t₂ := lt_of_le_of_lt ht₁.1 hlt
  obtain ⟨δ, hδ_pos, hδ_le, _⟩ :=
    eventually_le_of_lt_continuousOn hV_cont ht₂.1 ht₂.2 (lt_add_one (V t₂))
  have hstrict := strictAntiOn_of_deriv_neg (convex_Ico 0 (t₂ + δ))
    (hV_cont.mono fun _ hs ↦
      ⟨hs.1, lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hs.2) hδ_le⟩)
    (by
      rw [interior_Ico]
      exact fun s hs ↦ (hf_neg s hs.1 (lt_of_lt_of_le
        ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hs.2) hδ_le)).2)
  exact hstrict ⟨ht₁.1, by linarith⟩ ⟨ht₂.1, by linarith⟩ hlt

private lemma hasDerivAt_thetaMap_comp_sub_id {f V : ℝ → ℝ} {T : ℝ≥0∞} {v₀ t : ℝ}
    (hf_cont : ContinuousOn f (Ioi 0)) (hf_mono : StrictMonoOn f (Ioi 0))
    (hV_cont : ContinuousOn V {s : ℝ | 0 ≤ s ∧ ENNReal.ofReal s < T})
    (hV_c1 : ContDiffOn ℝ 1 V {s : ℝ | 0 < s ∧ ENNReal.ofReal s < T})
    (hV_pos : ∀ s, 0 < s → ENNReal.ofReal s < T → 0 < V s)
    (hV_le_v₀ : ∀ s, 0 ≤ s → ENNReal.ofReal s < T → V s ≤ v₀)
    (hV_deriv_neg : ∀ s, 0 < s → ENNReal.ofReal s < T → deriv V s < 0)
    (hV0_eq : V 0 = v₀) (hv₀_pos : 0 < v₀) (hfv₀_neg : f v₀ < 0)
    (ht_pos : 0 < t) (ht_T : ENNReal.ofReal t < T) :
    ContinuousOn (fun s ↦ thetaMap f v₀ (V s) - s) (Icc 0 t) ∧
    (∀ s ∈ Ioo 0 t,
      HasDerivAt (fun u ↦ thetaMap f v₀ (V u) - u) ((f (V s))⁻¹ * deriv V s - 1) s) := by
  have hsub_closed : Icc 0 t ⊆ {s : ℝ | 0 ≤ s ∧ ENNReal.ofReal s < T} := fun _ hs ↦
    ⟨hs.1, lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hs.2) ht_T⟩
  have hV_Icc : MapsTo V (Icc 0 t) (Icc 0 v₀) := fun s hs ↦ by
    have hs_mem := hsub_closed hs
    refine ⟨?_, hV_le_v₀ s hs_mem.1 hs_mem.2⟩
    rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
    · rw [hV0_eq]; exact le_of_lt hv₀_pos
    · exact le_of_lt (hV_pos s hs_pos hs_mem.2)
  have hstrict := strictAntiOn_of_deriv_neg (convex_Icc 0 t) (hV_cont.mono hsub_closed)
    (by
      rw [interior_Icc]
      exact fun u hu ↦
        hV_deriv_neg u hu.1 (lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (le_of_lt hu.2)) ht_T))
  refine ⟨((continuousOn_thetaMap hf_cont hf_mono hv₀_pos hfv₀_neg).comp
    (hV_cont.mono hsub_closed) hV_Icc).sub continuousOn_id, fun s hs ↦ ?_⟩
  have hs_T := lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (le_of_lt hs.2)) ht_T
  have hVs_lt : V s < v₀ := by
    have hlt := hstrict ⟨le_rfl, le_of_lt ht_pos⟩ (Ioo_subset_Icc_self hs) hs.1
    rwa [hV0_eq] at hlt
  exact ((hasDerivAt_thetaMap hf_cont hf_mono hv₀_pos hfv₀_neg
    ⟨hV_pos s hs.1 hs_T, hVs_lt⟩).comp s (hasDerivAt_of_contDiffOn hV_c1 hs.1 hs_T)).sub
    (hasDerivAt_id s)

/-- Blow-up time bounds and sharp pointwise solution and derivative bounds for a one-parameter
differential inequality `V'(t) ≤ f(V(t))` with `V(0) < λ*`.

Under a strictly increasing continuous right-hand side `f : (0, +∞) → ℝ` with zero `λ* > 0` and
a function `V` continuous on `[0, T*)`, positive and `C¹` on `(0, T*)` (with possibly infinite
domain endpoint `T : ℝ≥0∞`), satisfying `V(0) < λ*` and `V'(t) ≤ f(V(t))` on `(0, T*)`:
1. `T* < ∞` and `T* ≤ Θ(0)` where `Θ(x) = ∫_x^{V(0)} (-f(s))⁻¹ ds`;
2. `V(t) ≤ Θ⁻¹(t)` and `V'(t) ≤ f(Θ⁻¹(t))` for all `0 < t < T*`;
3. `f(V(0)) < 0` and `Θ(0) < V(0) / (-f(V(0)))` whenever `0 < V(0)`, and
   `T* ≤ V(0) / (-f(V(0)))`;
4. `V(t) ≤ V(0) + t f(V(0))` for all `0 ≤ t < T*`, and `0 < V(0) + t f(V(0))` with
   `V'(t) ≤ f(V(0) + t f(V(0)))` for all `0 < t < T*`. -/
theorem proposition_diffineq {f V : ℝ → ℝ} {T : ℝ≥0∞} {lamStar : ℝ}
    (hf_cont : ContinuousOn f (Ioi 0)) (hf_mono : StrictMonoOn f (Ioi 0))
    (hlam_pos : 0 < lamStar) (hlam_zero : f lamStar = 0)
    (hV_cont : ContinuousOn V {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < T})
    (hV_c1 : ContDiffOn ℝ 1 V {t : ℝ | 0 < t ∧ ENNReal.ofReal t < T})
    (hV_pos : ∀ t, 0 < t → ENNReal.ofReal t < T → 0 < V t) (hV0_lt : V 0 < lamStar)
    (hV_ineq : ∀ t, 0 < t → ENNReal.ofReal t < T → deriv V t ≤ f (V t)) :
    T < ⊤ ∧
    T ≤ ENNReal.ofReal (thetaMap f (V 0) 0) ∧
    (∀ t, 0 < t → ENNReal.ofReal t < T →
      V t ≤ thetaInv f (V 0) t ∧ deriv V t ≤ f (thetaInv f (V 0) t)) ∧
    (0 < V 0 → f (V 0) < 0 ∧ thetaMap f (V 0) 0 < V 0 / (-f (V 0))) ∧
    T ≤ ENNReal.ofReal (V 0 / (-f (V 0))) ∧
    (∀ t, 0 ≤ t → ENNReal.ofReal t < T → V t ≤ V 0 + t * f (V 0)) ∧
    (∀ t, 0 < t → ENNReal.ofReal t < T →
      0 < V 0 + t * f (V 0) ∧ deriv V t ≤ f (V 0 + t * f (V 0))) := by
  obtain ⟨hV_le_V0, hf_neg, _⟩ :=
    proposition_diffineq_step_a hf_mono hlam_pos hlam_zero hV_cont hV_c1 hV_pos hV0_lt hV_ineq
  rcases eq_zero_or_pos T with rfl | hT_pos
  · refine ⟨ENNReal.zero_lt_top, zero_le, fun _ _ ht ↦ absurd ht not_lt_zero, fun hV0_pos ↦ ?_,
      zero_le, fun _ _ ht ↦ absurd ht not_lt_zero, fun _ _ ht ↦ absurd ht not_lt_zero⟩
    have hfV0_neg : f (V 0) < 0 := by linarith [hf_mono hV0_pos hlam_pos hV0_lt]
    exact ⟨hfV0_neg, thetaMap_zero_lt_div_neg hf_cont hf_mono hV0_pos hfV0_neg⟩
  have hV0_pos : 0 < V 0 := by
    obtain ⟨δ, hδ_pos, hδ_le, _⟩ :=
      eventually_le_of_lt_continuousOn hV_cont le_rfl (by simpa using hT_pos) (lt_add_one (V 0))
    rw [zero_add] at hδ_le
    have ht₁_T := lt_of_lt_of_le
      ((ENNReal.ofReal_lt_ofReal_iff hδ_pos).mpr (half_lt_self hδ_pos)) hδ_le
    exact lt_of_lt_of_le (hV_pos (δ / 2) (half_pos hδ_pos) ht₁_T)
      (hV_le_V0 (δ / 2) (le_of_lt (half_pos hδ_pos)) ht₁_T)
  have hfV0_neg : f (V 0) < 0 := by linarith [hf_mono hV0_pos hlam_pos hV0_lt]
  have ht_le_theta : ∀ t, 0 < t → ENNReal.ofReal t < T → t ≤ thetaMap f (V 0) (V t) := by
    intro t ht_pos ht_T
    obtain ⟨hG_cont, hG_deriv⟩ := hasDerivAt_thetaMap_comp_sub_id hf_cont hf_mono hV_cont hV_c1
      hV_pos hV_le_V0 (fun s hs₁ hs₂ ↦ (hf_neg s hs₁ hs₂).2) rfl hV0_pos hfV0_neg ht_pos ht_T
    have hG_mono : MonotoneOn (fun s ↦ thetaMap f (V 0) (V s) - s) (Icc 0 t) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 t) hG_cont
        (by
          rw [interior_Icc]
          exact fun s hs ↦ (hG_deriv s hs).differentiableAt.differentiableWithinAt)
        (by
          rw [interior_Icc]
          intro s hs
          rw [(hG_deriv s hs).deriv]
          have hs_T := lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (le_of_lt hs.2)) ht_T
          have hfs_neg := (hf_neg s hs.1 hs_T).1
          have hratio : 1 ≤ (-deriv V s) / (-f (V s)) :=
            (one_le_div (by linarith)).mpr (by linarith [hV_ineq s hs.1 hs_T])
          have heq : (f (V s))⁻¹ * deriv V s = (-deriv V s) / (-f (V s)) := by
            rw [div_eq_mul_inv, inv_neg, mul_neg, neg_mul, neg_neg, mul_comm]
          linarith)
    have hcmp := hG_mono ⟨le_rfl, le_of_lt ht_pos⟩ ⟨le_of_lt ht_pos, le_rfl⟩ (le_of_lt ht_pos)
    dsimp only at hcmp
    rw [thetaMap_self, sub_zero] at hcmp
    linarith
  have hanti_th := strictAntiOn_thetaMap hf_cont hf_mono hV0_pos hfV0_neg
  have hanti_inv := strictAntiOn_thetaInv hf_cont hf_mono hV0_pos hfV0_neg
  have ht_lt_th0 : ∀ t, 0 < t → ENNReal.ofReal t < T → t < thetaMap f (V 0) 0 := fun t ht_pos ht_T ↦
    lt_of_le_of_lt (ht_le_theta t ht_pos ht_T)
      (hanti_th ⟨le_rfl, le_of_lt hV0_pos⟩
        ⟨le_of_lt (hV_pos t ht_pos ht_T), hV_le_V0 t (le_of_lt ht_pos) ht_T⟩ (hV_pos t ht_pos ht_T))
  have hT_le_th0 : T ≤ ENNReal.ofReal (thetaMap f (V 0) 0) := by
    by_contra hgt
    push Not at hgt
    exact lt_irrefl _ (ht_lt_th0 (thetaMap f (V 0) 0)
      (thetaMap_zero_pos hf_cont hf_mono hV0_pos hfV0_neg) hgt)
  have hth0_lt_div := thetaMap_zero_lt_div_neg hf_cont hf_mono hV0_pos hfV0_neg
  have hlinear_V : ∀ t, 0 ≤ t → ENNReal.ofReal t < T → V t ≤ V 0 + t * f (V 0) := by
    intro t ht0 ht_T
    rcases eq_or_lt_of_le ht0 with rfl | ht_pos
    · simp
    · have hH_deriv : ∀ s ∈ Ioo 0 t,
          HasDerivAt (fun u ↦ V u - (V 0 + u * f (V 0))) (deriv V s - f (V 0)) s := fun s hs ↦ by
        have hs_T := lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (le_of_lt hs.2)) ht_T
        have hmul : HasDerivAt (fun u : ℝ ↦ u * f (V 0)) (1 * f (V 0)) s :=
          (hasDerivAt_id s).mul_const (f (V 0))
        rw [one_mul] at hmul
        exact (hasDerivAt_of_contDiffOn hV_c1 hs.1 hs_T).sub (hmul.const_add (V 0))
      have hH_anti : AntitoneOn (fun s ↦ V s - (V 0 + s * f (V 0))) (Icc 0 t) :=
        antitoneOn_of_deriv_nonpos (convex_Icc 0 t)
          ((hV_cont.mono fun _ (hs : _ ∈ Icc 0 t) ↦
              ⟨hs.1, lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hs.2) ht_T⟩).sub
            (continuousOn_const.add (continuousOn_id.mul continuousOn_const)))
          (by
            rw [interior_Icc]
            exact fun s hs ↦ (hH_deriv s hs).differentiableAt.differentiableWithinAt)
          (by
            rw [interior_Icc]
            intro s hs
            rw [(hH_deriv s hs).deriv]
            have hs_T := lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (le_of_lt hs.2)) ht_T
            have hf_le := hf_mono.monotoneOn (hV_pos s hs.1 hs_T) hV0_pos
              (hV_le_V0 s (le_of_lt hs.1) hs_T)
            linarith [hV_ineq s hs.1 hs_T])
      have hcmp := hH_anti ⟨le_rfl, le_of_lt ht_pos⟩ ⟨le_of_lt ht_pos, le_rfl⟩ (le_of_lt ht_pos)
      linarith
  refine ⟨lt_of_le_of_lt hT_le_th0 ENNReal.ofReal_lt_top, hT_le_th0, fun t ht_pos ht_T ↦ ?_,
    fun _ ↦ ⟨hfV0_neg, hth0_lt_div⟩,
    le_trans hT_le_th0 (ENNReal.ofReal_le_ofReal (le_of_lt hth0_lt_div)), hlinear_V,
    fun t ht_pos ht_T ↦ ?_⟩
  · have hVt_pos := hV_pos t ht_pos ht_T
    have hVt_mem : V t ∈ Icc 0 (V 0) := ⟨le_of_lt hVt_pos, hV_le_V0 t (le_of_lt ht_pos) ht_T⟩
    have hV_le_inv : V t ≤ thetaInv f (V 0) t := by
      have h := hanti_inv.antitoneOn ⟨le_of_lt ht_pos, le_of_lt (ht_lt_th0 t ht_pos ht_T)⟩
        ((bijOn_thetaMap hf_cont hf_mono hV0_pos hfV0_neg).mapsTo hVt_mem)
        (ht_le_theta t ht_pos ht_T)
      rwa [thetaInv_thetaMap hf_cont hf_mono hV0_pos hfV0_neg hVt_mem] at h
    exact ⟨hV_le_inv, le_trans (hV_ineq t ht_pos ht_T)
      (hf_mono.monotoneOn hVt_pos (lt_of_lt_of_le hVt_pos hV_le_inv) hV_le_inv)⟩
  · have hVt_pos := hV_pos t ht_pos ht_T
    have hVt_le := hlinear_V t (le_of_lt ht_pos) ht_T
    have hlin_pos : 0 < V 0 + t * f (V 0) := lt_of_lt_of_le hVt_pos hVt_le
    exact ⟨hlin_pos, le_trans (hV_ineq t ht_pos ht_T)
      (hf_mono.monotoneOn hVt_pos hlin_pos hVt_le)⟩

/-- Specialization of `proposition_diffineq` when `f` extends continuously and strictly
monotonically to `[0, +∞)` with `f(λ*) = 0`: nonnegativity `0 ≤ V(t)` on `[0, T*)` automatically
implies strict positivity `0 < V(t)` on `[0, T*)`, yielding all bounds of `proposition_diffineq`. -/
theorem proposition_diffineq_of_continuousOn_Ici {f V : ℝ → ℝ} {T : ℝ≥0∞} {lamStar : ℝ}
    (hf_cont : ContinuousOn f (Ici 0)) (hf_mono : StrictMonoOn f (Ici 0))
    (hlam_pos : 0 < lamStar) (hlam_zero : f lamStar = 0)
    (hV_cont : ContinuousOn V {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < T})
    (hV_c1 : ContDiffOn ℝ 1 V {t : ℝ | 0 < t ∧ ENNReal.ofReal t < T})
    (hV_nonneg : ∀ t, 0 ≤ t → ENNReal.ofReal t < T → 0 ≤ V t) (hV0_lt : V 0 < lamStar)
    (hV_ineq : ∀ t, 0 < t → ENNReal.ofReal t < T → deriv V t ≤ f (V t)) :
    (∀ t, 0 ≤ t → ENNReal.ofReal t < T → 0 < V t) ∧
    T < ⊤ ∧
    T ≤ ENNReal.ofReal (thetaMap f (V 0) 0) ∧
    (∀ t, 0 < t → ENNReal.ofReal t < T →
      V t ≤ thetaInv f (V 0) t ∧ deriv V t ≤ f (thetaInv f (V 0) t)) ∧
    (0 < V 0 → f (V 0) < 0 ∧ thetaMap f (V 0) 0 < V 0 / (-f (V 0))) ∧
    T ≤ ENNReal.ofReal (V 0 / (-f (V 0))) ∧
    (∀ t, 0 ≤ t → ENNReal.ofReal t < T → V t ≤ V 0 + t * f (V 0)) ∧
    (∀ t, 0 < t → ENNReal.ofReal t < T →
      0 < V 0 + t * f (V 0) ∧ deriv V t ≤ f (V 0 + t * f (V 0))) := by
  have ⟨_, hV_le_V0⟩ := le_lamStar_on_Ico_of_deriv_le hf_mono (le_of_lt hlam_pos) hlam_zero hV_cont
    hV_c1 (fun t ht_pos htT ↦ hV_nonneg t (le_of_lt ht_pos) htT) hV0_lt hV_ineq
  have hV_pos_all : ∀ t, 0 ≤ t → ENNReal.ofReal t < T → 0 < V t := by
    intro t ht0 htT
    obtain ⟨δ, hδ_pos, hδ_le, _⟩ :=
      eventually_le_of_lt_continuousOn hV_cont ht0 htT (lt_add_one (V t))
    let t₂ : ℝ := t + δ / 2
    have ht_lt_t₂ : t < t₂ := by dsimp only [t₂]; linarith
    have ht₂_T : ENNReal.ofReal t₂ < T := lt_of_lt_of_le
      ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by dsimp only [t₂]; linarith)) hδ_le
    have hstrict := strictAntiOn_of_deriv_neg (convex_Icc t t₂)
      (hV_cont.mono fun _ (hs : _ ∈ Icc t t₂) ↦
        ⟨le_trans ht0 hs.1, lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hs.2) ht₂_T⟩)
      (by
        rw [interior_Icc]
        intro s hs
        have hs_pos : 0 < s := lt_of_le_of_lt ht0 hs.1
        have hs_T := lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (le_of_lt hs.2)) ht₂_T
        have hf_lt : f (V s) < 0 := by
          linarith [hf_mono (hV_nonneg s (le_of_lt hs_pos) hs_T) (le_of_lt hlam_pos)
            (lt_of_le_of_lt (hV_le_V0 s (le_of_lt hs_pos) hs_T) hV0_lt)]
        exact lt_of_le_of_lt (hV_ineq s hs_pos hs_T) hf_lt)
    exact lt_of_le_of_lt (hV_nonneg t₂ (le_of_lt (lt_of_le_of_lt ht0 ht_lt_t₂)) ht₂_T)
      (hstrict ⟨le_rfl, le_of_lt ht_lt_t₂⟩ ⟨le_of_lt ht_lt_t₂, le_rfl⟩ ht_lt_t₂)
  exact ⟨hV_pos_all, proposition_diffineq (hf_cont.mono Ioi_subset_Ici_self)
    (hf_mono.mono Ioi_subset_Ici_self) hlam_pos hlam_zero hV_cont hV_c1
    (fun t ht_pos htT ↦ hV_pos_all t (le_of_lt ht_pos) htT) hV0_lt hV_ineq⟩

end PropositionDiffIneq

/-! ### Exact Sharpness, Uniqueness, and Maximality of the Equality Solution -/

section Sharpness

/-- Sharpness characterization for the one-parameter differential inequality.

For any strictly increasing continuous function `f : (0, +∞) → ℝ` with zero `λ* > 0` and any
initial datum `V₀ ∈ (0, λ*)`, setting `T_max = Θ_{V₀}(0) > 0` and `W = Θ_{V₀}⁻¹`:
1. `W` is continuous on `[0, T_max]`, strictly positive on `[0, T_max)`, satisfies `W(0) = V₀`
   and `W(T_max) = 0`, is `C¹` on `(0, T_max)`, and satisfies `W'(t) = f(W(t))` on `(0, T_max)`;
2. Any continuous function `V` on `[0, T)` (with `T : ℝ≥0∞`), positive and `C¹` on `(0, T)`,
   satisfying `V(0) = V₀` and `V'(t) = f(V(t))` on `(0, T)` satisfies `T ≤ ENNReal.ofReal T_max`
   and `V(t) = W(t)` for all `t ∈ [0, T)`. -/
theorem remark_diffineq_sharpness {f : ℝ → ℝ} {lamStar V₀ : ℝ}
    (hf_cont : ContinuousOn f (Ioi 0)) (hf_mono : StrictMonoOn f (Ioi 0))
    (hlam_pos : 0 < lamStar) (hlam_zero : f lamStar = 0) (hV₀_mem : V₀ ∈ Ioo 0 lamStar) :
    let T_max : ℝ := thetaMap f V₀ 0
    let W : ℝ → ℝ := thetaInv f V₀
    0 < T_max ∧
    ContinuousOn W (Icc 0 T_max) ∧
    (∀ t ∈ Ico 0 T_max, 0 < W t) ∧
    W 0 = V₀ ∧
    W T_max = 0 ∧
    ContDiffOn ℝ 1 W (Ioo 0 T_max) ∧
    (∀ t ∈ Ioo 0 T_max, HasDerivAt W (f (W t)) t) ∧
    (∀ (T : ℝ≥0∞) (V : ℝ → ℝ),
      ContinuousOn V {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < T} →
      ContDiffOn ℝ 1 V {t : ℝ | 0 < t ∧ ENNReal.ofReal t < T} →
      (∀ t, 0 < t → ENNReal.ofReal t < T → 0 < V t) →
      V 0 = V₀ →
      (∀ t, 0 < t → ENNReal.ofReal t < T → deriv V t = f (V t)) →
      T ≤ ENNReal.ofReal T_max ∧
        ∀ t, 0 ≤ t → ENNReal.ofReal t < T → V t = W t) := by
  intro T_max W
  have hV₀_pos : 0 < V₀ := hV₀_mem.1
  have hV₀_lt : V₀ < lamStar := hV₀_mem.2
  have hfV₀_neg : f V₀ < 0 := by linarith [hf_mono hV₀_pos hlam_pos hV₀_lt]
  have hW_zero : W 0 = V₀ := thetaInv_zero hf_cont hf_mono hV₀_pos hfV₀_neg
  refine ⟨thetaMap_zero_pos hf_cont hf_mono hV₀_pos hfV₀_neg,
    continuousOn_thetaInv hf_cont hf_mono hV₀_pos hfV₀_neg,
    fun t ht ↦ by
      rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
      · rw [hW_zero]; exact hV₀_pos
      · exact (thetaInv_mem_Ioo hf_cont hf_mono hV₀_pos hfV₀_neg ⟨ht_pos, ht.2⟩).1,
    hW_zero, thetaInv_thetaMap_zero hf_cont hf_mono hV₀_pos hfV₀_neg,
    contDiffOn_thetaInv hf_cont hf_mono hV₀_pos hfV₀_neg,
    fun t ht ↦ hasDerivAt_thetaInv hf_cont hf_mono hV₀_pos hfV₀_neg ht, ?_⟩
  intro T V hV_cont hV_c1 hV_pos hV0 hV_eq
  have hV_ineq : ∀ t, 0 < t → ENNReal.ofReal t < T → deriv V t ≤ f (V t) := fun t ht₁ ht₂ ↦
    le_of_eq (hV_eq t ht₁ ht₂)
  have hV0_lt : V 0 < lamStar := hV0.symm ▸ hV₀_lt
  obtain ⟨_, hT_le, _, _, _, _, _⟩ :=
    proposition_diffineq hf_cont hf_mono hlam_pos hlam_zero hV_cont hV_c1 hV_pos hV0_lt hV_ineq
  rw [hV0] at hT_le
  refine ⟨hT_le, fun t ht0 ht_T ↦ ?_⟩
  rcases eq_or_lt_of_le ht0 with rfl | ht_pos
  · rw [hV0, hW_zero]
  · obtain ⟨hV_le_V0, hf_neg, _⟩ :=
      proposition_diffineq_step_a hf_mono hlam_pos hlam_zero hV_cont hV_c1 hV_pos hV0_lt hV_ineq
    obtain ⟨hG_cont, hG_deriv⟩ := hasDerivAt_thetaMap_comp_sub_id hf_cont hf_mono hV_cont hV_c1
      hV_pos (fun s hs₁ hs₂ ↦ hV0 ▸ hV_le_V0 s hs₁ hs₂)
      (fun s hs₁ hs₂ ↦ (hf_neg s hs₁ hs₂).2) hV0 hV₀_pos hfV₀_neg ht_pos ht_T
    have hG_deriv0 : ∀ s ∈ Ioo 0 t, HasDerivAt (fun u ↦ thetaMap f V₀ (V u) - u) 0 s := by
      intro s hs
      have hs_T := lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (le_of_lt hs.2)) ht_T
      have hzero : (f (V s))⁻¹ * deriv V s - 1 = 0 := by
        rw [hV_eq s hs.1 hs_T, inv_mul_cancel₀ (ne_of_lt (hf_neg s hs.1 hs_T).1), sub_self]
      simpa only [hzero] using hG_deriv s hs
    have hG_mono := monotoneOn_of_deriv_nonneg (convex_Icc 0 t) hG_cont
      (by
        rw [interior_Icc]
        exact fun s hs ↦ (hG_deriv0 s hs).differentiableAt.differentiableWithinAt)
      (by rw [interior_Icc]; intro s hs; rw [(hG_deriv0 s hs).deriv])
    have hG_anti := antitoneOn_of_deriv_nonpos (convex_Icc 0 t) hG_cont
      (by
        rw [interior_Icc]
        exact fun s hs ↦ (hG_deriv0 s hs).differentiableAt.differentiableWithinAt)
      (by rw [interior_Icc]; intro s hs; rw [(hG_deriv0 s hs).deriv])
    have hle := hG_mono ⟨le_rfl, le_of_lt ht_pos⟩ ⟨le_of_lt ht_pos, le_rfl⟩ (le_of_lt ht_pos)
    have hge := hG_anti ⟨le_rfl, le_of_lt ht_pos⟩ ⟨le_of_lt ht_pos, le_rfl⟩ (le_of_lt ht_pos)
    dsimp only at hle hge
    rw [hV0, thetaMap_self, sub_zero] at hle hge
    have hth_eq : thetaMap f V₀ (V t) = t := by linarith
    have hVt_mem : V t ∈ Icc 0 V₀ :=
      ⟨le_of_lt (hV_pos t ht_pos ht_T), hV0 ▸ hV_le_V0 t (le_of_lt ht_pos) ht_T⟩
    have hinv := thetaInv_thetaMap hf_cont hf_mono hV₀_pos hfV₀_neg hVt_mem
    rwa [hth_eq, eq_comm] at hinv

end Sharpness

end Papers.arxiv_2506_19582
