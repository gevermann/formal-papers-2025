/-
Copyright (c) 2025 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Bratus, Tatiana Yakushkina,
   Vladimir Posvyanski, "Flow-Based Modelling of Population Dynamics with Consecutive Continuous
   Mutations", arXiv:2512.08660 (v1), https://arxiv.org/abs/2512.08660. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Flow-Based Population Dynamics Model with Consecutive Continuous Mutations

Foundational operators, characteristic regions, boundary conditions, and analytic calculus
lemmas for the continuous mutation-selection flow PDE model of Bratus, Yakushkina, and Posvyanski
(`arXiv:2512.08660v1`, Sections 2, 3, and 6).

## Main declarations

- `Papers.arxiv_2512_08660.cumulativeVelocity`: cumulative mutation velocity
  `V(t) = ∫ τ in 0..t, v τ`.
- `Papers.arxiv_2512_08660.inverseCumulativeVelocity`: right/left inverse `V⁻¹` on `V '' [0, ∞)`.
- `Papers.arxiv_2512_08660.characteristicRegion₁`,
  `Papers.arxiv_2512_08660.characteristicRegion₂`,
  `Papers.arxiv_2512_08660.characteristicInterface`: the characteristic domains `D₁`, `D₂` and
  interface `x = V(t)`.
- `Papers.arxiv_2512_08660.advectionOperator`,
  `Papers.arxiv_2512_08660.advectionDiffusionOperator`: first-order and parabolic flow operators.
- `Papers.arxiv_2512_08660.localLogisticSource`,
  `Papers.arxiv_2512_08660.nonlocalCompetitionSource`: local logistic and nonlocal competition
  source terms.
- `Papers.arxiv_2512_08660.SatisfiesAdvectionReaction`,
  `Papers.arxiv_2512_08660.SatisfiesAdvectionDiffusion`: pointwise PDE satisfaction predicates.
- `Papers.arxiv_2512_08660.domainTruncationDiscrepancy`: truncated-domain `L²` adequacy integral.
- `Papers.arxiv_2512_08660.hasDerivAt_characteristicIntegral_x_nonneg`,
  `Papers.arxiv_2512_08660.hasDerivAt_characteristicIntegral_t_nonneg`: characteristic integral
  derivatives on `[0, ∞) × [0, ∞)`.

## Source correspondence

- `Bratus2025.tex:115-135`.
- `Bratus2025.tex:141-150`.
- `Bratus2025.tex:161-187` (cumulative velocity `V(t)` and domains `D₁`, `D₂`).
- `Bratus2025.tex:497-504`.
-/

public section

open MeasureTheory Set Filter
open scoped Topology Interval

namespace Papers.arxiv_2512_08660

/-! ### Cumulative Mutation Velocity and Characteristic Regions -/

/-- Cumulative mutation velocity `V(t) = ∫ τ in 0..t, v τ` for a time-dependent mutation rate
`v : ℝ → ℝ`. -/
noncomputable def cumulativeVelocity (v : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ τ in (0 : ℝ)..t, v τ

lemma cumulativeVelocity_def (v : ℝ → ℝ) (t : ℝ) :
    cumulativeVelocity v t = ∫ τ in (0 : ℝ)..t, v τ := by
  unfold cumulativeVelocity; rfl

@[simp]
lemma cumulativeVelocity_zero (v : ℝ → ℝ) : cumulativeVelocity v 0 = 0 := by
  simp [cumulativeVelocity]

/-- Fundamental theorem of calculus for the cumulative mutation velocity `V(t)`. -/
theorem hasDerivAt_cumulativeVelocity {v : ℝ → ℝ} (hv : Continuous v) (t : ℝ) :
    HasDerivAt (cumulativeVelocity v) (v t) t := by
  unfold cumulativeVelocity
  exact intervalIntegral.integral_hasDerivAt_right
    (hv.intervalIntegrable 0 t) (hv.stronglyMeasurableAtFilter volume (𝓝 t)) hv.continuousAt

/-- `cumulativeVelocity v` is differentiable everywhere when `v` is continuous. -/
theorem differentiable_cumulativeVelocity {v : ℝ → ℝ} (hv : Continuous v) :
    Differentiable ℝ (cumulativeVelocity v) :=
  fun t ↦ (hasDerivAt_cumulativeVelocity hv t).differentiableAt

/-- `cumulativeVelocity v` is continuous everywhere when `v` is continuous. -/
theorem continuous_cumulativeVelocity {v : ℝ → ℝ} (hv : Continuous v) :
    Continuous (cumulativeVelocity v) :=
  (differentiable_cumulativeVelocity hv).continuous

/-- If `v` is continuous and strictly positive on `[0, ∞)`, then `cumulativeVelocity v` is
strictly increasing on `[0, ∞)`. -/
theorem strictMonoOn_cumulativeVelocity {v : ℝ → ℝ} (hv : Continuous v)
    (hv_pos : ∀ t ≥ 0, 0 < v t) :
    StrictMonoOn (cumulativeVelocity v) (Ici 0) := by
  intro a ha b hb hab
  obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope (cumulativeVelocity v) hab
    (continuous_cumulativeVelocity hv).continuousOn
    (fun t _ ↦ (hasDerivAt_cumulativeVelocity hv t).differentiableAt.differentiableWithinAt)
  rw [(hasDerivAt_cumulativeVelocity hv c).deriv] at hslope
  have hc_pos : 0 < v c := hv_pos c (le_trans ha hc.1.le)
  rw [eq_div_iff (sub_ne_zero.mpr hab.ne')] at hslope
  nlinarith [sub_pos.mpr hab]

/-- If `v` is non-negative on `[0, ∞)`, then `cumulativeVelocity v t ≥ 0` for all `t ≥ 0`. -/
theorem cumulativeVelocity_nonneg {v : ℝ → ℝ}
    (hv_nonneg : ∀ t ≥ 0, 0 ≤ v t) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ cumulativeVelocity v t := by
  unfold cumulativeVelocity
  exact intervalIntegral.integral_nonneg ht (fun τ hτ ↦ hv_nonneg τ hτ.1)

/-- Characteristic region `D₁ = {(x, t) : x ≥ V(t), t ≥ 0}` influenced by initial data
at `t = 0`. -/
def characteristicRegion₁ (v : ℝ → ℝ) : Set (ℝ × ℝ) :=
  {p | cumulativeVelocity v p.2 ≤ p.1 ∧ 0 ≤ p.2}

/-- Open interior `D₁° = {(x, t) : x > V(t), t > 0}` of the initial-data characteristic region. -/
def openCharacteristicRegion₁ (v : ℝ → ℝ) : Set (ℝ × ℝ) :=
  {p | cumulativeVelocity v p.2 < p.1 ∧ 0 < p.2}

/-- Characteristic region `D₂ = {(x, t) : 0 ≤ x < V(t), t ≥ 0}` influenced by boundary inflow at
`x = 0`. -/
def characteristicRegion₂ (v : ℝ → ℝ) : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ p.1 < cumulativeVelocity v p.2 ∧ 0 ≤ p.2}

/-- Open interior `D₂° = {(x, t) : 0 < x < V(t), t > 0}` of the boundary-inflow region. -/
def openCharacteristicRegion₂ (v : ℝ → ℝ) : Set (ℝ × ℝ) :=
  {p | 0 < p.1 ∧ p.1 < cumulativeVelocity v p.2 ∧ 0 < p.2}

@[simp]
lemma mem_characteristicRegion₁_iff {v : ℝ → ℝ} {p : ℝ × ℝ} :
    p ∈ characteristicRegion₁ v ↔ cumulativeVelocity v p.2 ≤ p.1 ∧ 0 ≤ p.2 := by
  unfold characteristicRegion₁; rfl

@[simp]
lemma mem_openCharacteristicRegion₁_iff {v : ℝ → ℝ} {p : ℝ × ℝ} :
    p ∈ openCharacteristicRegion₁ v ↔ cumulativeVelocity v p.2 < p.1 ∧ 0 < p.2 := by
  unfold openCharacteristicRegion₁; rfl

@[simp]
lemma mem_characteristicRegion₂_iff {v : ℝ → ℝ} {p : ℝ × ℝ} :
    p ∈ characteristicRegion₂ v ↔ 0 ≤ p.1 ∧ p.1 < cumulativeVelocity v p.2 ∧ 0 ≤ p.2 := by
  unfold characteristicRegion₂; rfl

@[simp]
lemma mem_openCharacteristicRegion₂_iff {v : ℝ → ℝ} {p : ℝ × ℝ} :
    p ∈ openCharacteristicRegion₂ v ↔ 0 < p.1 ∧ p.1 < cumulativeVelocity v p.2 ∧ 0 < p.2 := by
  unfold openCharacteristicRegion₂; rfl

/-- Characteristic interface `x = V(t)` (`t ≥ 0`) separating `D₁` and `D₂`. -/
def characteristicInterface (v : ℝ → ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 = cumulativeVelocity v p.2 ∧ 0 ≤ p.2}

@[simp]
lemma mem_characteristicInterface_iff {v : ℝ → ℝ} {p : ℝ × ℝ} :
    p ∈ characteristicInterface v ↔ p.1 = cumulativeVelocity v p.2 ∧ 0 ≤ p.2 := by
  unfold characteristicInterface; rfl

/-- When `v ≥ 0` on `[0, ∞)`, every point `(x, t) ∈ D₁` lies in the nonnegative quadrant
`[0, ∞) × [0, ∞)`. -/
theorem characteristicRegion₁_subset_nonneg {v : ℝ → ℝ} (hv_nonneg : ∀ t ≥ 0, 0 ≤ v t)
    {p : ℝ × ℝ} (hp : p ∈ characteristicRegion₁ v) : 0 ≤ p.1 ∧ 0 ≤ p.2 := by
  rw [mem_characteristicRegion₁_iff] at hp
  exact ⟨le_trans (cumulativeVelocity_nonneg hv_nonneg hp.2) hp.1, hp.2⟩

/-- When `v ≥ 0` on `[0, ∞)`, the characteristic regions `D₁` and `D₂` cover the nonnegative
quadrant `[0, ∞) × [0, ∞)`. -/
theorem characteristicRegion₁_union_characteristicRegion₂ {v : ℝ → ℝ}
    (hv_nonneg : ∀ t ≥ 0, 0 ≤ v t) :
    characteristicRegion₁ v ∪ characteristicRegion₂ v = Ici 0 ×ˢ Ici 0 := by
  ext p
  simp only [mem_union, mem_characteristicRegion₁_iff, mem_characteristicRegion₂_iff,
    mem_prod, mem_Ici]
  constructor
  · rintro (⟨hVx, ht⟩ | ⟨hx, _, ht⟩)
    · exact ⟨le_trans (cumulativeVelocity_nonneg hv_nonneg ht) hVx, ht⟩
    · exact ⟨hx, ht⟩
  · rintro ⟨hx, ht⟩
    rcases le_or_gt (cumulativeVelocity v p.2) p.1 with hle | hlt
    · exact Or.inl ⟨hle, ht⟩
    · exact Or.inr ⟨hx, hlt, ht⟩

/-- The characteristic regions `D₁` and `D₂` are disjoint. -/
theorem characteristicRegion₁_disjoint_characteristicRegion₂ (v : ℝ → ℝ) :
    Disjoint (characteristicRegion₁ v) (characteristicRegion₂ v) := by
  rw [Set.disjoint_left]
  intro p hp₁ hp₂
  rw [mem_characteristicRegion₁_iff] at hp₁
  rw [mem_characteristicRegion₂_iff] at hp₂
  linarith

/-! ### Inverse Cumulative Mutation Velocity -/

/-- Inverse cumulative velocity `V⁻¹(s)` on `[0, ∞)` defined via `Function.invFunOn` on `Ici 0`
(defaulting to `0` outside `V '' Ici 0`). -/
noncomputable def inverseCumulativeVelocity (v : ℝ → ℝ) (s : ℝ) : ℝ :=
  Function.invFunOn (cumulativeVelocity v) (Ici 0) s

lemma inverseCumulativeVelocity_def (v : ℝ → ℝ) (s : ℝ) :
    inverseCumulativeVelocity v s = Function.invFunOn (cumulativeVelocity v) (Ici 0) s := by
  unfold inverseCumulativeVelocity; rfl

/-- For every `t ≥ 0`, `V(t)` lies in `V '' Ici 0`. -/
theorem cumulativeVelocity_mem_image {v : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t) :
    cumulativeVelocity v t ∈ cumulativeVelocity v '' Ici 0 :=
  ⟨t, ht, rfl⟩

/-- Any `s` with `0 ≤ s ≤ V(t)` for some `t ≥ 0` lies in `V '' Ici 0`. -/
theorem mem_image_cumulativeVelocity_of_le {v : ℝ → ℝ} (hv : Continuous v)
    {t s : ℝ} (ht : 0 ≤ t) (hs0 : 0 ≤ s) (hst : s ≤ cumulativeVelocity v t) :
    s ∈ cumulativeVelocity v '' Ici 0 := by
  have h0 : cumulativeVelocity v 0 = 0 := cumulativeVelocity_zero v
  have hivt := intermediate_value_Icc ht (continuous_cumulativeVelocity hv).continuousOn
  have hs_mem : s ∈ Icc (cumulativeVelocity v 0) (cumulativeVelocity v t) := by
    rw [h0]; exact ⟨hs0, hst⟩
  obtain ⟨τ, hτ, hVτ⟩ := hivt hs_mem
  exact ⟨τ, hτ.1, hVτ⟩

/-- Right-inverse identity `V(V⁻¹(s)) = s` for `s ∈ V '' Ici 0`. -/
theorem cumulativeVelocity_inverseCumulativeVelocity {v : ℝ → ℝ} {s : ℝ}
    (hs : s ∈ cumulativeVelocity v '' Ici 0) :
    cumulativeVelocity v (inverseCumulativeVelocity v s) = s :=
  Function.invFunOn_eq hs

/-- Non-negativity `0 ≤ V⁻¹(s)` for `s ∈ V '' Ici 0`. -/
theorem inverseCumulativeVelocity_nonneg {v : ℝ → ℝ} {s : ℝ}
    (hs : s ∈ cumulativeVelocity v '' Ici 0) :
    0 ≤ inverseCumulativeVelocity v s :=
  Function.invFunOn_mem hs

/-- Left-inverse identity `V⁻¹(V(t)) = t` for `t ≥ 0` when `V` is strictly increasing on
`[0, ∞)`. -/
theorem inverseCumulativeVelocity_cumulativeVelocity {v : ℝ → ℝ}
    (hV_mono : StrictMonoOn (cumulativeVelocity v) (Ici 0)) {t : ℝ} (ht : 0 ≤ t) :
    inverseCumulativeVelocity v (cumulativeVelocity v t) = t := by
  have ht_img : cumulativeVelocity v t ∈ cumulativeVelocity v '' Ici 0 := ⟨t, mem_Ici.mpr ht, rfl⟩
  have hinj : Set.InjOn (cumulativeVelocity v) (Ici 0) := hV_mono.injOn
  exact hinj (inverseCumulativeVelocity_nonneg ht_img) (mem_Ici.mpr ht)
    (cumulativeVelocity_inverseCumulativeVelocity ht_img)

@[simp]
theorem inverseCumulativeVelocity_zero {v : ℝ → ℝ}
    (hV_mono : StrictMonoOn (cumulativeVelocity v) (Ici 0)) :
    inverseCumulativeVelocity v 0 = 0 := by
  have h := inverseCumulativeVelocity_cumulativeVelocity hV_mono le_rfl
  rwa [cumulativeVelocity_zero] at h

/-- Continuity of `V⁻¹` at any interior value `s` with `0 < s < V(t₀)` for some `t₀ > 0`. -/
theorem continuousAt_inverseCumulativeVelocity {v : ℝ → ℝ} (hv : Continuous v)
    (hv_pos : ∀ t ≥ 0, 0 < v t) {t₀ s : ℝ} (ht₀ : 0 < t₀)
    (hs0 : 0 < s) (hst₀ : s < cumulativeVelocity v t₀) :
    ContinuousAt (inverseCumulativeVelocity v) s := by
  have hV_mono := strictMonoOn_cumulativeVelocity hv hv_pos
  have hs_img : s ∈ cumulativeVelocity v '' Ici 0 :=
    mem_image_cumulativeVelocity_of_le hv ht₀.le hs0.le hst₀.le
  let ts := inverseCumulativeVelocity v s
  have hts_nonneg : 0 ≤ ts := inverseCumulativeVelocity_nonneg hs_img
  have hV_ts : cumulativeVelocity v ts = s := cumulativeVelocity_inverseCumulativeVelocity hs_img
  have hts_pos : 0 < ts := by
    by_contra hle
    have hts0 : ts = 0 := le_antisymm (not_lt.mp hle) hts_nonneg
    rw [hts0, cumulativeVelocity_zero] at hV_ts
    linarith
  have hts_lt : ts < t₀ := by
    by_contra hle
    have h1 := hV_mono.monotoneOn ht₀.le hts_nonneg (not_lt.mp hle)
    linarith
  rw [Metric.continuousAt_iff]
  intro ε hε
  let a := max (ts / 2) (ts - ε / 2)
  let b := min ((ts + t₀) / 2) (ts + ε / 2)
  have ha_pos : 0 < a := lt_max_of_lt_left (half_pos hts_pos)
  have ha_lt : a < ts := max_lt (by linarith) (by linarith)
  have hb_gt : ts < b := lt_min (by linarith) (by linarith)
  have hb_nonneg : 0 ≤ b := le_trans hts_nonneg hb_gt.le
  have hb_lt : b < t₀ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hVa_lt : cumulativeVelocity v a < s := by
    rw [← hV_ts]; exact hV_mono ha_pos.le hts_nonneg ha_lt
  have hVb_gt : s < cumulativeVelocity v b := by
    rw [← hV_ts]; exact hV_mono hts_nonneg hb_nonneg hb_gt
  refine ⟨min (s - cumulativeVelocity v a) (cumulativeVelocity v b - s),
    lt_min (sub_pos.mpr hVa_lt) (sub_pos.mpr hVb_gt), fun y hy ↦ ?_⟩
  rw [Real.dist_eq] at hy ⊢
  have hy_abs := abs_lt.mp hy
  have hy_gt_Va : cumulativeVelocity v a < y := by
    linarith [min_le_left (s - cumulativeVelocity v a) (cumulativeVelocity v b - s)]
  have hy_lt_Vb : y < cumulativeVelocity v b := by
    linarith [min_le_right (s - cumulativeVelocity v a) (cumulativeVelocity v b - s)]
  have hy_lt_Vt₀ : y < cumulativeVelocity v t₀ :=
    lt_trans hy_lt_Vb (hV_mono hb_nonneg ht₀.le hb_lt)
  have hy_pos : 0 < y := lt_trans (by
    rw [← cumulativeVelocity_zero v]
    exact hV_mono le_rfl ha_pos.le ha_pos) hy_gt_Va
  have hy_img : y ∈ cumulativeVelocity v '' Ici 0 :=
    mem_image_cumulativeVelocity_of_le hv ht₀.le hy_pos.le hy_lt_Vt₀.le
  have hty_nonneg : 0 ≤ inverseCumulativeVelocity v y := inverseCumulativeVelocity_nonneg hy_img
  have hV_ty : cumulativeVelocity v (inverseCumulativeVelocity v y) = y :=
    cumulativeVelocity_inverseCumulativeVelocity hy_img
  have ha_lt_ty : a < inverseCumulativeVelocity v y := by
    by_contra hle
    have := hV_mono.monotoneOn hty_nonneg ha_pos.le (not_lt.mp hle)
    linarith
  have hty_lt_b : inverseCumulativeVelocity v y < b := by
    by_contra hle
    have := hV_mono.monotoneOn hb_nonneg hty_nonneg (not_lt.mp hle)
    linarith
  have ha_ge : ts - ε / 2 ≤ a := le_max_right _ _
  have hb_le : b ≤ ts + ε / 2 := min_le_right _ _
  rw [abs_lt]
  constructor <;> linarith

/-- Derivative `(V⁻¹)'(s) = (v (V⁻¹(s)))⁻¹` at any interior value `0 < s < V(t₀)`. -/
theorem hasDerivAt_inverseCumulativeVelocity {v : ℝ → ℝ} (hv : Continuous v)
    (hv_pos : ∀ t ≥ 0, 0 < v t) {t₀ s : ℝ} (ht₀ : 0 < t₀)
    (hs0 : 0 < s) (hst₀ : s < cumulativeVelocity v t₀) :
    HasDerivAt (inverseCumulativeVelocity v) (v (inverseCumulativeVelocity v s))⁻¹ s := by
  have hs_img : s ∈ cumulativeVelocity v '' Ici 0 :=
    mem_image_cumulativeVelocity_of_le hv ht₀.le hs0.le hst₀.le
  have h_nonneg : 0 ≤ inverseCumulativeVelocity v s := inverseCumulativeVelocity_nonneg hs_img
  refine HasDerivAt.of_local_left_inverse
    (continuousAt_inverseCumulativeVelocity hv hv_pos ht₀ hs0 hst₀)
    (hasDerivAt_cumulativeVelocity hv (inverseCumulativeVelocity v s))
    (ne_of_gt (hv_pos _ h_nonneg)) ?_
  filter_upwards [Ioo_mem_nhds hs0 hst₀] with y hy
  exact cumulativeVelocity_inverseCumulativeVelocity
    (mem_image_cumulativeVelocity_of_le hv ht₀.le hy.1.le hy.2.le)

/-! ### Differential Operators and Population Source Terms -/

/-- First-order advection operator `∂ₜ u(x,t) + v(t) ∂ₓ u(x,t)` along characteristics
(`Bratus2025.tex`, Eq. (115)). -/
noncomputable def advectionOperator (v : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  deriv (fun s ↦ u x s) t + v t * deriv (fun ξ ↦ u ξ t) x

lemma advectionOperator_def (v : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    advectionOperator v u x t =
      deriv (fun s ↦ u x s) t + v t * deriv (fun ξ ↦ u ξ t) x := by
  unfold advectionOperator; rfl

/-- Advection-diffusion operator `∂ₜ u(x,t) + v(t) ∂ₓ u(x,t) - μ² ∂ₓ² u(x,t)` accounting for
reverse mutations (`Bratus2025.tex`, Eq. (126)). -/
noncomputable def advectionDiffusionOperator (v : ℝ → ℝ) (μ : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  advectionOperator v u x t - μ ^ 2 * deriv (fun ξ ↦ deriv (fun η ↦ u η t) ξ) x

lemma advectionDiffusionOperator_def (v : ℝ → ℝ) (μ : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    advectionDiffusionOperator v μ u x t =
      advectionOperator v u x t - μ ^ 2 * deriv (fun ξ ↦ deriv (fun η ↦ u η t) ξ) x := by
  unfold advectionDiffusionOperator; rfl

@[simp]
lemma advectionDiffusionOperator_zero (v : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    advectionDiffusionOperator v 0 u x t = advectionOperator v u x t := by
  simp [advectionDiffusionOperator]

/-- Local logistic population source term `F(u)(x,t) = r(x,t) (q(x) - u(x,t)) u(x,t)`
(`Bratus2025.tex`, Eq. (141)). -/
def localLogisticSource (r : ℝ → ℝ → ℝ) (q : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  r x t * (q x - u x t) * u x t

@[simp]
lemma localLogisticSource_apply (r : ℝ → ℝ → ℝ) (q : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    localLogisticSource r q u x t = r x t * (q x - u x t) * u x t := by
  unfold localLogisticSource; rfl

/-- Nonlocal competition population source term
`F(u)(x,t) = r(x,t) (q(x) - γ ∫₀ˣ u(ξ,t) dξ - u(x,t)) u(x,t)` (`Bratus2025.tex`, Eq. (148)). -/
noncomputable def nonlocalCompetitionSource (r : ℝ → ℝ → ℝ) (q : ℝ → ℝ) (γ : ℝ)
    (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  r x t * (q x - γ * (∫ ξ in (0 : ℝ)..x, u ξ t) - u x t) * u x t

@[simp]
lemma nonlocalCompetitionSource_zero (r : ℝ → ℝ → ℝ) (q : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    nonlocalCompetitionSource r q 0 u x t = localLogisticSource r q u x t := by
  simp [nonlocalCompetitionSource, localLogisticSource]

/-- Predicate that `u` satisfies the first-order advection-reaction PDE `∂ₜ u + v(t) ∂ₓ u = F(u)`
pointwise on a set `S ⊆ ℝ × ℝ`. -/
def SatisfiesAdvectionReaction (v : ℝ → ℝ) (F : (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ)
    (u : ℝ → ℝ → ℝ) (S : Set (ℝ × ℝ)) : Prop :=
  ∀ p ∈ S, advectionOperator v u p.1 p.2 = F u p.1 p.2

/-- Predicate that `u` satisfies the advection-diffusion PDE
`∂ₜ u + v(t) ∂ₓ u - μ² ∂ₓ² u = F(u)` pointwise on a set `S ⊆ ℝ × ℝ`
(`Bratus2025.tex`, Eq. (126)). -/
def SatisfiesAdvectionDiffusion (v : ℝ → ℝ) (μ : ℝ) (F : (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ)
    (u : ℝ → ℝ → ℝ) (S : Set (ℝ × ℝ)) : Prop :=
  ∀ p ∈ S, advectionDiffusionOperator v μ u p.1 p.2 = F u p.1 p.2

@[simp]
lemma satisfiesAdvectionDiffusion_zero (v : ℝ → ℝ) (F : (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ)
    (u : ℝ → ℝ → ℝ) (S : Set (ℝ × ℝ)) :
    SatisfiesAdvectionDiffusion v 0 F u S ↔ SatisfiesAdvectionReaction v F u S := by
  simp [SatisfiesAdvectionDiffusion, SatisfiesAdvectionReaction]

/-- Predicate that `u` satisfies initial data `u(x,0) = φ(x)` for `x ≥ 0` and boundary inflow
`u(0,t) = g(t)` for `t ≥ 0` (`Bratus2025.tex`, Eq. (133)). -/
def SatisfiesBoundaryData (φ g : ℝ → ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  (∀ x ≥ 0, u x 0 = φ x) ∧ (∀ t ≥ 0, u 0 t = g t)

/-- Homogeneous Neumann boundary condition `∂ₓ u(x̄, t) = 0` for `t ≥ 0` on a truncated domain
`[0, x̄]` (`Bratus2025.tex`, Eq. (497)). -/
def neumannRightBoundary (xBar : ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  ∀ t ≥ 0, deriv (fun ξ ↦ u ξ t) xBar = 0

/-- Truncated-domain `L²` adequacy functional
`Δ(u₁, u₂, x̄, T) = ∫₀^{x̄} ∫₀^T (u₁(x,t) - u₂(x,t))² dt dx` (`Bratus2025.tex`, Eq. (502)). -/
noncomputable def domainTruncationDiscrepancy (u₁ u₂ : ℝ → ℝ → ℝ) (xBar T : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..xBar, ∫ t in (0 : ℝ)..T, (u₁ x t - u₂ x t) ^ 2

lemma domainTruncationDiscrepancy_symm (u₁ u₂ : ℝ → ℝ → ℝ) (xBar T : ℝ) :
    domainTruncationDiscrepancy u₁ u₂ xBar T = domainTruncationDiscrepancy u₂ u₁ xBar T := by
  unfold domainTruncationDiscrepancy
  congr 1 with x
  congr 1 with t
  ring

lemma domainTruncationDiscrepancy_self (u : ℝ → ℝ → ℝ) (xBar T : ℝ) :
    domainTruncationDiscrepancy u u xBar T = 0 := by
  simp [domainTruncationDiscrepancy]

/-- Non-negativity of the truncated-domain `L²` discrepancy `Δ(u₁, u₂, x̄, T) ≥ 0` for
`x̄ ≥ 0` and `T ≥ 0`. -/
theorem domainTruncationDiscrepancy_nonneg (u₁ u₂ : ℝ → ℝ → ℝ) {xBar T : ℝ}
    (hx : 0 ≤ xBar) (hT : 0 ≤ T) :
    0 ≤ domainTruncationDiscrepancy u₁ u₂ xBar T := by
  unfold domainTruncationDiscrepancy
  refine intervalIntegral.integral_nonneg hx fun x _ ↦ ?_
  exact intervalIntegral.integral_nonneg hT fun t _ ↦ sq_nonneg _

/-! ### Characteristic Calculus Helpers -/

/-- Partial differentiability in `x` of a jointly differentiable function `Z : ℝ → ℝ → ℝ`. -/
theorem differentiableAt_fst_of_uncurry {Z : ℝ → ℝ → ℝ} {x t : ℝ}
    (hZ : DifferentiableAt ℝ (Function.uncurry Z) (x, t)) :
    DifferentiableAt ℝ (fun ξ ↦ Z ξ t) x := by
  have h : DifferentiableAt ℝ (fun ξ ↦ (ξ, t)) x :=
    differentiableAt_id.prodMk (differentiableAt_const t)
  exact hZ.comp x h

/-- Partial differentiability in `t` of a jointly differentiable function `Z : ℝ → ℝ → ℝ`. -/
theorem differentiableAt_snd_of_uncurry {Z : ℝ → ℝ → ℝ} {x t : ℝ}
    (hZ : DifferentiableAt ℝ (Function.uncurry Z) (x, t)) :
    DifferentiableAt ℝ (fun s ↦ Z x s) t := by
  have h : DifferentiableAt ℝ (fun s ↦ (x, s)) t :=
    (differentiableAt_const x).prodMk differentiableAt_id
  exact hZ.comp t h

private lemma hasDerivAt_uncurry_curve {f : ℝ × ℝ → ℝ} {L : ℝ × ℝ →L[ℝ] ℝ}
    {c : ℝ → ℝ × ℝ} {dc : ℝ × ℝ} {t : ℝ}
    (hf : HasFDerivAt f L (c t)) (hc : HasDerivAt c dc t) :
    HasDerivAt (fun s ↦ f (c s)) (L dc) t :=
  hf.comp_hasDerivAt t hc

/-- Chain rule along a characteristic curve `x = γ(t)` with `γ'(t) = v(t)`:
`d/dt Z(γ(t), t) = (∂ₜ Z + v(t) ∂ₓ Z)(γ(t), t)`. -/
theorem hasDerivAt_along_characteristic {v : ℝ → ℝ} {Z : ℝ → ℝ → ℝ} {γ : ℝ → ℝ} {t : ℝ}
    (hγ : HasDerivAt γ (v t) t)
    (hZ : DifferentiableAt ℝ (Function.uncurry Z) (γ t, t)) :
    HasDerivAt (fun s ↦ Z (γ s) s) (advectionOperator v Z (γ t) t) t := by
  let f : ℝ × ℝ → ℝ := Function.uncurry Z
  let L : ℝ × ℝ →L[ℝ] ℝ := fderiv ℝ f (γ t, t)
  have hf : HasFDerivAt f L (γ t, t) := hZ.hasFDerivAt
  have hx0 : HasDerivAt (fun ξ ↦ (ξ, t)) (1, 0) (γ t) :=
    (hasDerivAt_id (γ t)).prodMk (hasDerivAt_const (γ t) t)
  have ht0 : HasDerivAt (fun s ↦ (γ t, s)) (0, 1) t :=
    (hasDerivAt_const t (γ t)).prodMk (hasDerivAt_id t)
  have hcurve0 : HasDerivAt (fun s ↦ (γ s, s)) (v t, 1) t :=
    hγ.prodMk (hasDerivAt_id t)
  have hx : HasDerivAt (fun ξ ↦ Z ξ t) (L (1, 0)) (γ t) :=
    hasDerivAt_uncurry_curve (c := fun ξ ↦ (ξ, t)) hf hx0
  have ht : HasDerivAt (fun s ↦ Z (γ t) s) (L (0, 1)) t :=
    hasDerivAt_uncurry_curve (c := fun s ↦ (γ t, s)) hf ht0
  have hcurve : HasDerivAt (fun s ↦ Z (γ s) s) (L (v t, 1)) t :=
    hasDerivAt_uncurry_curve (c := fun s ↦ (γ s, s)) hf hcurve0
  have hvec : (v t, (1 : ℝ)) = v t • ((1 : ℝ), (0 : ℝ)) + (1 : ℝ) • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  have hL : L (v t, 1) = advectionOperator v Z (γ t) t := by
    rw [hvec, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, one_mul,
      advectionOperator_def, hx.deriv, ht.deriv]
    ring
  rwa [hL] at hcurve

/-! ### Differentiation of Characteristic Integrals -/

private noncomputable def shiftedCharIntegral (r : ℝ → ℝ → ℝ) (v : ℝ → ℝ) (y t : ℝ) : ℝ :=
  ∫ τ in (0 : ℝ)..t, r (y + cumulativeVelocity v τ) τ

private theorem hasDerivAt_shiftedCharIntegral_y {r r_x : ℝ → ℝ → ℝ}
    (hr_cont : Continuous (Function.uncurry r))
    (hrx_cont : Continuous (Function.uncurry r_x))
    (hrx_deriv : ∀ x t, HasDerivAt (fun ξ ↦ r ξ t) (r_x x t) x)
    {v : ℝ → ℝ} (hv : Continuous v) (y₀ t₀ : ℝ) :
    HasDerivAt (fun y ↦ shiftedCharIntegral r v y t₀)
      (∫ τ in (0 : ℝ)..t₀, r_x (y₀ + cumulativeVelocity v τ) τ) y₀ := by
  let V := cumulativeVelocity v
  have hV_cont : Continuous V := continuous_cumulativeVelocity hv
  let f : ℝ → ℝ → ℝ := fun y τ ↦ r (y + V τ) τ
  let f' : ℝ → ℝ → ℝ := fun y τ ↦ r_x (y + V τ) τ
  have hf_cont : Continuous (Function.uncurry f) := by
    change Continuous (fun p : ℝ × ℝ ↦ r (p.1 + V p.2) p.2)
    exact hr_cont.comp ((continuous_fst.add (hV_cont.comp continuous_snd)).prodMk continuous_snd)
  have hf'_cont : Continuous (Function.uncurry f') := by
    change Continuous (fun p : ℝ × ℝ ↦ r_x (p.1 + V p.2) p.2)
    exact hrx_cont.comp ((continuous_fst.add (hV_cont.comp continuous_snd)).prodMk continuous_snd)
  have hf_hasDeriv : ∀ y τ, HasDerivAt (fun z ↦ f z τ) (f' y τ) y := by
    intro y τ
    have h1 : HasDerivAt (fun z ↦ z + V τ) 1 y := (hasDerivAt_id y).add_const (V τ)
    have h2 : HasDerivAt ((fun ξ ↦ r ξ τ) ∘ (fun z ↦ z + V τ)) (r_x (y + V τ) τ * 1) y :=
      (hrx_deriv (y + V τ) τ).comp y h1
    simpa [Function.comp_def, f, f'] using h2
  have hF := intervalIntegral.hasFDerivAt_integral_of_continuousOn_fderiv
    (𝕜 := ℝ) (μ := volume) (a := 0) (b := t₀) (x₀ := y₀) univ_mem
    hf_cont.continuousOn
    (fun τ _ y _ ↦ (hf_hasDeriv y τ).differentiableAt.differentiableWithinAt)
    (by
      have h_eq : (fun p : ℝ × ℝ ↦ fderiv ℝ (fun z ↦ f z p.2) p.1) =
          fun p : ℝ × ℝ ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (f' p.1 p.2) := by
        ext p
        rw [(hf_hasDeriv p.1 p.2).hasFDerivAt.fderiv]
        rfl
      rw [h_eq]
      exact ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ (1 : ℝ →L[ℝ] ℝ)).continuous.comp
        hf'_cont).continuousOn)
  have hD : HasDerivAt (fun y ↦ ∫ τ in (0 : ℝ)..t₀, f y τ)
      ((∫ τ in (0 : ℝ)..t₀, fderiv ℝ (fun z ↦ f z τ) y₀) 1) y₀ :=
    hF.hasDerivAt
  have h_fn_eq : (fun τ ↦ fderiv ℝ (fun z ↦ f z τ) y₀) =
      fun τ ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (f' y₀ τ) := by
    ext τ
    rw [(hf_hasDeriv y₀ τ).hasFDerivAt.fderiv]
    rfl
  have h_fn_cont : Continuous (fun τ ↦ fderiv ℝ (fun z ↦ f z τ) y₀) := by
    rw [h_fn_eq]
    exact (ContinuousLinearMap.smulRightL ℝ ℝ ℝ (1 : ℝ →L[ℝ] ℝ)).continuous.comp
      (hf'_cont.comp (continuous_const.prodMk continuous_id))
  have h_int_eq : (∫ τ in (0 : ℝ)..t₀, fderiv ℝ (fun z ↦ f z τ) y₀) 1 =
      ∫ τ in (0 : ℝ)..t₀, f' y₀ τ := by
    simp only [intervalIntegral.intervalIntegral_eq_integral_uIoc, smul_apply]
    congr 1
    rw [ContinuousLinearMap.integral_apply (h_fn_cont.integrableOn_uIoc)]
    congr 1 with τ
    rw [congrFun h_fn_eq τ]
    simp
  simpa [shiftedCharIntegral, f, f', h_int_eq] using hD

private theorem continuous_shiftedCharIntegral_yDeriv {r_x : ℝ → ℝ → ℝ}
    (hrx_cont : Continuous (Function.uncurry r_x))
    {v : ℝ → ℝ} (hv : Continuous v) :
    Continuous (fun p : ℝ × ℝ ↦ ∫ τ in (0 : ℝ)..p.2, r_x (p.1 + cumulativeVelocity v τ) τ) := by
  let g : (ℝ × ℝ) × ℝ → ℝ := fun q ↦ r_x (q.1.1 + cumulativeVelocity v q.2) q.2
  have hg_cont : Continuous (Function.uncurry fun p : ℝ × ℝ ↦ fun τ : ℝ ↦
      r_x (p.1 + cumulativeVelocity v τ) τ) := by
    change Continuous g
    exact hrx_cont.comp
      (((continuous_fst.comp continuous_fst).add
        ((continuous_cumulativeVelocity hv).comp continuous_snd)).prodMk continuous_snd)
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (μ := volume) hg_cont continuous_snd

private theorem hasDerivAt_shiftedCharIntegral_t {r : ℝ → ℝ → ℝ}
    (hr_cont : Continuous (Function.uncurry r))
    {v : ℝ → ℝ} (hv : Continuous v) (y₀ t₀ : ℝ) :
    HasDerivAt (fun t ↦ shiftedCharIntegral r v y₀ t)
      (r (y₀ + cumulativeVelocity v t₀) t₀) t₀ := by
  unfold shiftedCharIntegral
  have h_cont : Continuous (fun τ ↦ r (y₀ + cumulativeVelocity v τ) τ) :=
    hr_cont.comp ((continuous_const.add (continuous_cumulativeVelocity hv)).prodMk continuous_id)
  exact intervalIntegral.integral_hasDerivAt_right
    (h_cont.intervalIntegrable 0 t₀)
    (h_cont.stronglyMeasurableAtFilter volume (𝓝 t₀)) h_cont.continuousAt

/-- Partial derivative in `x` of the characteristic integral
`I(x, t) = ∫ τ in 0..t, r (x - V(t) + V(τ)) τ`. -/
theorem hasDerivAt_characteristicIntegral_x {r r_x : ℝ → ℝ → ℝ}
    (hr_cont : Continuous (Function.uncurry r))
    (hrx_cont : Continuous (Function.uncurry r_x))
    (hrx_deriv : ∀ x t, HasDerivAt (fun ξ ↦ r ξ t) (r_x x t) x)
    {v : ℝ → ℝ} (hv : Continuous v) (x₀ t₀ : ℝ) :
    HasDerivAt
      (fun x ↦ ∫ τ in (0 : ℝ)..t₀, r (x - cumulativeVelocity v t₀ + cumulativeVelocity v τ) τ)
      (∫ τ in (0 : ℝ)..t₀, r_x (x₀ - cumulativeVelocity v t₀ + cumulativeVelocity v τ) τ) x₀ := by
  have h1 : HasDerivAt (fun x ↦ x - cumulativeVelocity v t₀) 1 x₀ :=
    (hasDerivAt_id x₀).sub_const _
  have h2 := (hasDerivAt_shiftedCharIntegral_y hr_cont hrx_cont hrx_deriv hv
    (x₀ - cumulativeVelocity v t₀) t₀).comp x₀ h1
  have h_fn : ((fun y ↦ shiftedCharIntegral r v y t₀) ∘ fun x ↦ x - cumulativeVelocity v t₀) =
      fun x ↦ ∫ τ in (0 : ℝ)..t₀, r (x - cumulativeVelocity v t₀ + cumulativeVelocity v τ) τ := by
    ext x
    simp [shiftedCharIntegral]
  rw [h_fn, mul_one] at h2
  exact h2

/-- Partial derivative in `t` of the characteristic integral
`I(x, t) = ∫ τ in 0..t, r (x - V(t) + V(τ)) τ` satisfies the characteristic transport identity
`∂ₜ I(x, t) = r(x, t) - v(t) ∂ₓ I(x, t)`. -/
theorem hasDerivAt_characteristicIntegral_t {r r_x : ℝ → ℝ → ℝ}
    (hr_cont : Continuous (Function.uncurry r))
    (hrx_cont : Continuous (Function.uncurry r_x))
    (hrx_deriv : ∀ x t, HasDerivAt (fun ξ ↦ r ξ t) (r_x x t) x)
    {v : ℝ → ℝ} (hv : Continuous v) (x₀ t₀ : ℝ) :
    HasDerivAt
      (fun t ↦ ∫ τ in (0 : ℝ)..t, r (x₀ - cumulativeVelocity v t + cumulativeVelocity v τ) τ)
      (r x₀ t₀ - v t₀ *
        ∫ τ in (0 : ℝ)..t₀, r_x (x₀ - cumulativeVelocity v t₀ + cumulativeVelocity v τ) τ) t₀ := by
  let V := cumulativeVelocity v
  let y : ℝ → ℝ := fun t ↦ x₀ - V t
  let J : ℝ → ℝ → ℝ := shiftedCharIntegral r v
  let Jy : ℝ → ℝ → ℝ := fun z t ↦ ∫ τ in (0 : ℝ)..t, r_x (z + V τ) τ
  have hy_deriv : HasDerivAt y (-v t₀) t₀ := by
    have h0 : HasDerivAt (fun _ : ℝ ↦ x₀) 0 t₀ := hasDerivAt_const t₀ x₀
    have hV : HasDerivAt V (v t₀) t₀ := hasDerivAt_cumulativeVelocity hv t₀
    convert h0.sub hV using 1
    simp
  have hJ_t : HasDerivAt (fun t ↦ J (y t₀) t) (r (y t₀ + V t₀) t₀) t₀ :=
    hasDerivAt_shiftedCharIntegral_t hr_cont hv (y t₀) t₀
  have hJy_cont : Continuous (Function.uncurry Jy) :=
    continuous_shiftedCharIntegral_yDeriv hrx_cont hv
  rw [hasDerivAt_iff_tendsto_slope_zero] at hy_deriv hJ_t ⊢
  have h_decomp : (fun s : ℝ ↦ s⁻¹ • (J (y (t₀ + s)) (t₀ + s) - J (y t₀) t₀)) =
      fun s : ℝ ↦
        s⁻¹ • (J (y (t₀ + s)) (t₀ + s) - J (y t₀) (t₀ + s)) +
        s⁻¹ • (J (y t₀) (t₀ + s) - J (y t₀) t₀) := by
    ext s
    rw [← smul_add, sub_add_sub_cancel]
  change Tendsto (fun s : ℝ ↦ s⁻¹ • (J (y (t₀ + s)) (t₀ + s) - J (y t₀) t₀))
    (𝓝[≠] 0) (𝓝 (r x₀ t₀ - v t₀ * Jy (y t₀) t₀))
  rw [h_decomp]
  have h_first : Tendsto (fun s : ℝ ↦ s⁻¹ • (J (y (t₀ + s)) (t₀ + s) - J (y t₀) (t₀ + s)))
      (𝓝[≠] 0) (𝓝 (-v t₀ * Jy (y t₀) t₀)) := by
    have h_mvt : ∀ s : ℝ, ∃ ξ ∈ uIcc (y t₀) (y (t₀ + s)),
        J (y (t₀ + s)) (t₀ + s) - J (y t₀) (t₀ + s) = Jy ξ (t₀ + s) * (y (t₀ + s) - y t₀) := by
      intro s
      rcases le_total (y t₀) (y (t₀ + s)) with hle | hle
      · rcases eq_or_lt_of_le hle with heq | hlt
        · exact ⟨y t₀, left_mem_uIcc, by simp [heq]⟩
        · obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope (fun z ↦ J z (t₀ + s)) hlt
            (fun z _ ↦
              (hasDerivAt_shiftedCharIntegral_y hr_cont hrx_cont hrx_deriv hv z
                (t₀ + s)).continuousAt.continuousWithinAt)
            (fun z _ ↦
              (hasDerivAt_shiftedCharIntegral_y hr_cont hrx_cont hrx_deriv hv z
                (t₀ + s)).differentiableAt.differentiableWithinAt)
          rw [(hasDerivAt_shiftedCharIntegral_y hr_cont hrx_cont hrx_deriv hv ξ
            (t₀ + s)).deriv] at hslope
          refine ⟨ξ, uIcc_of_le hle ▸ Ioo_subset_Icc_self hξ, ?_⟩
          rw [eq_div_iff (sub_ne_zero.mpr hlt.ne')] at hslope
          exact hslope.symm
      · rcases eq_or_lt_of_le hle with heq | hlt
        · exact ⟨y t₀, left_mem_uIcc, by simp [heq]⟩
        · obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope (fun z ↦ J z (t₀ + s)) hlt
            (fun z _ ↦
              (hasDerivAt_shiftedCharIntegral_y hr_cont hrx_cont hrx_deriv hv z
                (t₀ + s)).continuousAt.continuousWithinAt)
            (fun z _ ↦
              (hasDerivAt_shiftedCharIntegral_y hr_cont hrx_cont hrx_deriv hv z
                (t₀ + s)).differentiableAt.differentiableWithinAt)
          rw [(hasDerivAt_shiftedCharIntegral_y hr_cont hrx_cont hrx_deriv hv ξ
            (t₀ + s)).deriv] at hslope
          refine ⟨ξ, uIcc_of_ge hle ▸ Ioo_subset_Icc_self hξ, ?_⟩
          rw [eq_div_iff (sub_ne_zero.mpr hlt.ne')] at hslope
          have := congrArg Neg.neg hslope
          linarith
    choose ξ hξ_mem hξ_eq using h_mvt
    have hshift_tendsto : Tendsto (fun s : ℝ ↦ t₀ + s) (𝓝[≠] 0) (𝓝 t₀) :=
      tendsto_nhdsWithin_of_tendsto_nhds (by simpa using (continuous_id.const_add t₀).tendsto 0)
    have hξ_tendsto : Tendsto ξ (𝓝[≠] 0) (𝓝 (y t₀)) := by
      have hy_cont : Continuous y := continuous_const.sub (continuous_cumulativeVelocity hv)
      have hy_lim : Tendsto (fun s : ℝ ↦ y (t₀ + s)) (𝓝[≠] 0) (𝓝 (y t₀)) :=
        (hy_cont.tendsto t₀).comp hshift_tendsto
      have hmin : Tendsto (fun s : ℝ ↦ min (y t₀) (y (t₀ + s))) (𝓝[≠] 0) (𝓝 (y t₀)) := by
        simpa using Tendsto.min (tendsto_const_nhds (x := y t₀)) hy_lim
      have hmax : Tendsto (fun s : ℝ ↦ max (y t₀) (y (t₀ + s))) (𝓝[≠] 0) (𝓝 (y t₀)) := by
        simpa using Tendsto.max (tendsto_const_nhds (x := y t₀)) hy_lim
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hmin hmax ?_ ?_
      · filter_upwards with s
        exact inf_le_iff.mpr ((mem_uIcc.mp (hξ_mem s)).imp And.left And.left)
      · filter_upwards with s
        exact le_sup_iff.mpr
          ((mem_uIcc.mp (hξ_mem s)).elim (fun h ↦ Or.inr h.2) (fun h ↦ Or.inl h.2))
    have hJy_tendsto : Tendsto (fun s : ℝ ↦ Jy (ξ s) (t₀ + s)) (𝓝[≠] 0) (𝓝 (Jy (y t₀) t₀)) := by
      have h_pair : Tendsto (fun s : ℝ ↦ (ξ s, t₀ + s)) (𝓝[≠] 0) (𝓝 (y t₀, t₀)) :=
        hξ_tendsto.prodMk_nhds hshift_tendsto
      exact (hJy_cont.tendsto (y t₀, t₀)).comp h_pair
    have h_rewrite : (fun s : ℝ ↦ s⁻¹ • (J (y (t₀ + s)) (t₀ + s) - J (y t₀) (t₀ + s))) =
        fun s : ℝ ↦ (s⁻¹ • (y (t₀ + s) - y t₀)) * Jy (ξ s) (t₀ + s) := by
      ext s
      rw [hξ_eq s, smul_eq_mul, smul_eq_mul]
      ring
    rw [h_rewrite]
    simpa [mul_comm] using hy_deriv.mul hJy_tendsto
  have h_second : Tendsto (fun s : ℝ ↦ s⁻¹ • (J (y t₀) (t₀ + s) - J (y t₀) t₀))
      (𝓝[≠] 0) (𝓝 (r x₀ t₀)) := by
    have hy0 : y t₀ + V t₀ = x₀ := by simp [y, V]
    simpa [hy0] using hJ_t
  convert h_first.add h_second using 2
  dsimp [Jy, y, V]
  ring

private def nonnegTaylorExt (r r_x : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  r (max x 0) (max t 0) + r_x 0 (max t 0) * min x 0

private def nonnegDerivExt (r_x : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  r_x (max x 0) (max t 0)

private lemma continuous_nonnegDerivExt {r_x : ℝ → ℝ → ℝ}
    (hrx_cont : ContinuousOn (Function.uncurry r_x) (Ici 0 ×ˢ Ici 0)) :
    Continuous (Function.uncurry (nonnegDerivExt r_x)) := by
  have hmap : Continuous (fun p : ℝ × ℝ ↦ (max p.1 0, max p.2 0)) :=
    (continuous_fst.max continuous_const).prodMk (continuous_snd.max continuous_const)
  exact hrx_cont.comp_continuous hmap fun p ↦ ⟨le_max_right p.1 0, le_max_right p.2 0⟩

private lemma continuous_nonnegTaylorExt {r r_x : ℝ → ℝ → ℝ}
    (hr_cont : ContinuousOn (Function.uncurry r) (Ici 0 ×ˢ Ici 0))
    (hrx_cont : ContinuousOn (Function.uncurry r_x) (Ici 0 ×ˢ Ici 0)) :
    Continuous (Function.uncurry (nonnegTaylorExt r r_x)) := by
  have h1 : Continuous (fun p : ℝ × ℝ ↦ Function.uncurry r (max p.1 0, max p.2 0)) :=
    hr_cont.comp_continuous
      ((continuous_fst.max continuous_const).prodMk (continuous_snd.max continuous_const))
      fun p ↦ ⟨le_max_right p.1 0, le_max_right p.2 0⟩
  have h2 : Continuous (fun p : ℝ × ℝ ↦ Function.uncurry r_x (0, max p.2 0)) :=
    hrx_cont.comp_continuous
      (continuous_const.prodMk (continuous_snd.max continuous_const))
      fun p ↦ ⟨le_rfl, le_max_right p.2 0⟩
  have h3 : Continuous (fun p : ℝ × ℝ ↦ min p.1 0) :=
    continuous_fst.min continuous_const
  exact h1.add (h2.mul h3)

private lemma hasDerivAt_nonnegTaylorExt {r r_x : ℝ → ℝ → ℝ}
    (hrx_deriv : ∀ x ≥ 0, ∀ t ≥ 0, HasDerivWithinAt (fun ξ ↦ r ξ t) (r_x x t) (Ici 0) x)
    (x t : ℝ) :
    HasDerivAt (fun ξ ↦ nonnegTaylorExt r r_x ξ t) (nonnegDerivExt r_x x t) x := by
  set t' : ℝ := max t 0
  have ht' : 0 ≤ t' := le_max_right t 0
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hev : (fun ξ ↦ nonnegTaylorExt r r_x ξ t) =ᶠ[𝓝 x]
        fun ξ ↦ r 0 t' + r_x 0 t' * ξ := by
      filter_upwards [Iio_mem_nhds hx] with ξ (hξ : ξ < 0)
      simp [nonnegTaylorExt, t', max_eq_right hξ.le, min_eq_left hξ.le]
    have hd : HasDerivAt (fun ξ ↦ r 0 t' + r_x 0 t' * ξ) (0 + r_x 0 t' * 1) x :=
      (hasDerivAt_const x (r 0 t')).add ((hasDerivAt_id x).const_mul (r_x 0 t'))
    rw [zero_add, mul_one] at hd
    have hderiv_eq : nonnegDerivExt r_x x t = r_x 0 t' := by
      simp [nonnegDerivExt, t', max_eq_right hx.le]
    rw [hderiv_eq]
    exact hd.congr_of_eventuallyEq hev
  · rw [hasDerivAt_iff_tendsto_slope_zero]
    have hderiv_eq : nonnegDerivExt r_x 0 t = r_x 0 t' := by
      simp [nonnegDerivExt, t']
    rw [hderiv_eq]
    have h_compl : ({(0 : ℝ)}ᶜ : Set ℝ) = Iio 0 ∪ Ioi 0 := by
      ext s
      simp only [mem_compl_iff, mem_singleton_iff, mem_union, mem_Iio, mem_Ioi]
      exact ne_iff_lt_or_gt
    change Tendsto
      (fun s : ℝ ↦ s⁻¹ • (nonnegTaylorExt r r_x (0 + s) t - nonnegTaylorExt r r_x 0 t))
      (𝓝[{(0 : ℝ)}ᶜ] 0) (𝓝 (r_x 0 t'))
    rw [h_compl, nhdsWithin_union]
    refine Tendsto.sup ?_ ?_
    · have hev :
          (fun s : ℝ ↦ s⁻¹ • (nonnegTaylorExt r r_x (0 + s) t - nonnegTaylorExt r r_x 0 t))
          =ᶠ[𝓝[Iio 0] 0] fun _ ↦ r_x 0 t' := by
        filter_upwards [self_mem_nhdsWithin] with s (hs : s < 0)
        simp only [zero_add, nonnegTaylorExt, t', max_eq_right hs.le, min_eq_left hs.le,
          max_self, min_self, mul_zero, add_zero, add_sub_cancel_left, smul_eq_mul]
        rw [mul_comm (r_x 0 t') s, inv_mul_cancel_left₀ hs.ne]
      exact tendsto_const_nhds.congr' hev.symm
    · have hr0 : Tendsto (slope (fun ξ ↦ r ξ t') 0)
          (𝓝[Ici (0 : ℝ) \ {0}] 0) (𝓝 (r_x 0 t')) :=
        hasDerivWithinAt_iff_tendsto_slope.mp (hrx_deriv 0 le_rfl t' ht')
      have h_ici_eq : Ici (0 : ℝ) \ {0} = Ioi (0 : ℝ) := by
        ext s
        simp only [Set.mem_sdiff, mem_Ici, mem_singleton_iff, mem_Ioi]
        exact (and_congr_right fun _ ↦ ne_comm).trans lt_iff_le_and_ne.symm
      rw [h_ici_eq] at hr0
      have hev :
          (fun s : ℝ ↦ s⁻¹ • (nonnegTaylorExt r r_x (0 + s) t - nonnegTaylorExt r r_x 0 t))
          =ᶠ[𝓝[Ioi 0] 0] slope (fun ξ ↦ r ξ t') 0 := by
        filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
        rw [slope_def_module]
        simp [nonnegTaylorExt, t', max_eq_left hs.le, min_eq_right hs.le]
      exact hr0.congr' hev.symm
  · have hev : (fun ξ ↦ nonnegTaylorExt r r_x ξ t) =ᶠ[𝓝 x] fun ξ ↦ r ξ t' := by
      filter_upwards [Ioi_mem_nhds hx] with ξ (hξ : 0 < ξ)
      simp [nonnegTaylorExt, t', max_eq_left hξ.le, min_eq_right hξ.le]
    have hd : HasDerivAt (fun ξ ↦ r ξ t') (r_x x t') x :=
      (hrx_deriv x hx.le t' ht').hasDerivAt (Ici_mem_nhds hx)
    have hderiv_eq : nonnegDerivExt r_x x t = r_x x t' := by
      simp [nonnegDerivExt, t', max_eq_left hx.le]
    rw [hderiv_eq]
    exact hd.congr_of_eventuallyEq hev

private lemma integral_nonnegTaylorExt_eq {r r_x : ℝ → ℝ → ℝ} {v : ℝ → ℝ}
    (hv_nonneg : ∀ τ ≥ 0, 0 ≤ v τ) {x t : ℝ} (ht : 0 ≤ t)
    (hx : cumulativeVelocity v t ≤ x) :
    (∫ τ in (0 : ℝ)..t,
      nonnegTaylorExt r r_x (x - cumulativeVelocity v t + cumulativeVelocity v τ) τ) =
    ∫ τ in (0 : ℝ)..t, r (x - cumulativeVelocity v t + cumulativeVelocity v τ) τ := by
  refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
  rw [uIcc_of_le ht] at hτ
  have hVτ : 0 ≤ cumulativeVelocity v τ := cumulativeVelocity_nonneg hv_nonneg hτ.1
  have harg : 0 ≤ x - cumulativeVelocity v t + cumulativeVelocity v τ := by linarith
  simp [nonnegTaylorExt, max_eq_left harg, min_eq_right harg, max_eq_left hτ.1]

private lemma integral_nonnegDerivExt_eq {r_x : ℝ → ℝ → ℝ} {v : ℝ → ℝ}
    (hv_nonneg : ∀ τ ≥ 0, 0 ≤ v τ) {x t : ℝ} (ht : 0 ≤ t)
    (hx : cumulativeVelocity v t ≤ x) :
    (∫ τ in (0 : ℝ)..t,
      nonnegDerivExt r_x (x - cumulativeVelocity v t + cumulativeVelocity v τ) τ) =
    ∫ τ in (0 : ℝ)..t, r_x (x - cumulativeVelocity v t + cumulativeVelocity v τ) τ := by
  refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
  rw [uIcc_of_le ht] at hτ
  have hVτ : 0 ≤ cumulativeVelocity v τ := cumulativeVelocity_nonneg hv_nonneg hτ.1
  have harg : 0 ≤ x - cumulativeVelocity v t + cumulativeVelocity v τ := by linarith
  simp [nonnegDerivExt, max_eq_left harg, max_eq_left hτ.1]

/-- Partial derivative in `x` of the characteristic integral on `[0, ∞) × [0, ∞)` when
`t₀ > 0` and `x₀ > V(t₀)`. -/
theorem hasDerivAt_characteristicIntegral_x_nonneg {r r_x : ℝ → ℝ → ℝ}
    (hr_cont : ContinuousOn (Function.uncurry r) (Ici 0 ×ˢ Ici 0))
    (hrx_cont : ContinuousOn (Function.uncurry r_x) (Ici 0 ×ˢ Ici 0))
    (hrx_deriv : ∀ x ≥ 0, ∀ t ≥ 0, HasDerivWithinAt (fun ξ ↦ r ξ t) (r_x x t) (Ici 0) x)
    {v : ℝ → ℝ} (hv : Continuous v) (hv_nonneg : ∀ τ ≥ 0, 0 ≤ v τ)
    {x₀ t₀ : ℝ} (ht₀ : 0 < t₀) (hx₀ : cumulativeVelocity v t₀ < x₀) :
    HasDerivAt
      (fun x ↦ ∫ τ in (0 : ℝ)..t₀, r (x - cumulativeVelocity v t₀ + cumulativeVelocity v τ) τ)
      (∫ τ in (0 : ℝ)..t₀, r_x (x₀ - cumulativeVelocity v t₀ + cumulativeVelocity v τ) τ) x₀ := by
  have hExt := hasDerivAt_characteristicIntegral_x
    (continuous_nonnegTaylorExt hr_cont hrx_cont) (continuous_nonnegDerivExt hrx_cont)
    (hasDerivAt_nonnegTaylorExt hrx_deriv) hv x₀ t₀
  rw [integral_nonnegDerivExt_eq hv_nonneg ht₀.le hx₀.le] at hExt
  refine hExt.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hx₀] with x (hx : cumulativeVelocity v t₀ < x)
  exact (integral_nonnegTaylorExt_eq hv_nonneg ht₀.le hx.le).symm

/-- Partial derivative in `t` of the characteristic integral on `[0, ∞) × [0, ∞)` when
`t₀ > 0` and `x₀ > V(t₀)`. -/
theorem hasDerivAt_characteristicIntegral_t_nonneg {r r_x : ℝ → ℝ → ℝ}
    (hr_cont : ContinuousOn (Function.uncurry r) (Ici 0 ×ˢ Ici 0))
    (hrx_cont : ContinuousOn (Function.uncurry r_x) (Ici 0 ×ˢ Ici 0))
    (hrx_deriv : ∀ x ≥ 0, ∀ t ≥ 0, HasDerivWithinAt (fun ξ ↦ r ξ t) (r_x x t) (Ici 0) x)
    {v : ℝ → ℝ} (hv : Continuous v) (hv_nonneg : ∀ τ ≥ 0, 0 ≤ v τ)
    {x₀ t₀ : ℝ} (ht₀ : 0 < t₀) (hx₀ : cumulativeVelocity v t₀ < x₀) :
    HasDerivAt
      (fun t ↦ ∫ τ in (0 : ℝ)..t, r (x₀ - cumulativeVelocity v t + cumulativeVelocity v τ) τ)
      (r x₀ t₀ - v t₀ *
        ∫ τ in (0 : ℝ)..t₀, r_x (x₀ - cumulativeVelocity v t₀ + cumulativeVelocity v τ) τ) t₀ := by
  have hExt := hasDerivAt_characteristicIntegral_t
    (continuous_nonnegTaylorExt hr_cont hrx_cont) (continuous_nonnegDerivExt hrx_cont)
    (hasDerivAt_nonnegTaylorExt hrx_deriv) hv x₀ t₀
  have hx₀_nonneg : 0 ≤ x₀ := le_trans (cumulativeVelocity_nonneg hv_nonneg ht₀.le) hx₀.le
  have hr_eq : nonnegTaylorExt r r_x x₀ t₀ = r x₀ t₀ := by
    simp [nonnegTaylorExt, max_eq_left hx₀_nonneg, min_eq_right hx₀_nonneg, max_eq_left ht₀.le]
  rw [hr_eq, integral_nonnegDerivExt_eq hv_nonneg ht₀.le hx₀.le] at hExt
  refine hExt.congr_of_eventuallyEq ?_
  have hV_mem : {t : ℝ | cumulativeVelocity v t < x₀} ∈ 𝓝 t₀ :=
    (continuous_cumulativeVelocity hv).continuousAt.preimage_mem_nhds (Iio_mem_nhds hx₀)
  filter_upwards [inter_mem (Ioi_mem_nhds ht₀) hV_mem] with
    t ⟨(ht : 0 < t), (hx : cumulativeVelocity v t < x₀)⟩
  exact (integral_nonnegTaylorExt_eq hv_nonneg ht.le hx.le).symm

end Papers.arxiv_2512_08660
