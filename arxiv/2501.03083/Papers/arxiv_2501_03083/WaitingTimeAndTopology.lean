module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandre Chemin, Jonathan Lambrechts,
   Nicolas Moës, Jean-François Remacle, "Solving the Porous Medium Equation with the eXtreme
   Mesh deformation approach (X-Mesh)", arXiv:2501.03083, https://arxiv.org/abs/2501.03083v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alexandre Chemin, Jonathan Lambrechts, Nicolas Moës, and Jean-François Remacle, "Solving the
Porous Medium Equation with the eXtreme Mesh deformation approach (X-Mesh)", arXiv:2501.03083
(2025-01-06), https://arxiv.org/abs/2501.03083v1. Original paper copyright (c) 2025 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See Papers/arxiv_2501_03083/README.md.
-/

public import Papers.arxiv_2501_03083.PorousMedium

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Waiting Time Phenomena and Interface Topology Changes (`arXiv:2501.03083v1`)

This module formalizes (under standard Lean axioms) Sections 4.2 and 4.3 of Alexandre Chemin,
Jonathan Lambrechts, Nicolas Moës, and Jean-François Remacle, *Solving the Porous Medium Equation
with the eXtreme Mesh deformation approach (X-Mesh)* (`arXiv:2501.03083v1`).

## Main declarations

* **Section 4.2 — Waiting time phenomena (`eq:waitingTime1`, `eq:wTanalytic`, `fig:wt1D`)**:
  `waitingTimeInit`, `waitingTimeInit_nonneg`, `continuous_waitingTimeInit`,
  `pmePhase_waitingTimeInit`, `support_waitingTimeInit`, `pmeInterface_waitingTimeInit`,
  `waitingTimeInit_rpow_eq_of_mem_Icc`, `waitingTimeInit_rpow_eq`,
  `contDiff_one_waitingTimeInit_rpow`, `deriv_waitingTimeInit_rpow_zero`,
  `deriv_waitingTimeInit_rpow_neg_pi`, `waitingTimeInit_darcyVelocity_tendsto_zero`,
  `analyticalWaitingTime`, `analyticalWaitingTime_pos`,
  `strictAntiOn_analyticalWaitingTime_left`, `strictMonoOn_analyticalWaitingTime_right`,
  `one_div_two_mul_le_analyticalWaitingTime`, `analyticalWaitingTime_le_two_div_three_mul`, and
  exact benchmark values at `γ = 1 / 20` (`0.05`) for `m ∈ {1, 3, 5, 7}`.
* **Section 4.3 — Interface topology changes (`fig:coal`, `fig:vanish`)**:
  `fiveDisksPhase`, `isOpen_fiveDisksPhase`, `pairwise_disjoint_closedBall_of_lt_dist`,
  `frontier_ball_eq_sphere`, `frontier_fiveDisksPhase_eq_iUnion_sphere`,
  `pmeInterface_of_pmePhase_eq_fiveDisksPhase`, `not_isConnected_fiveDisksPhase`,
  `isConnected_coalescedBall`, `fiveDisksWitness2D`, `annulusPhase`, `isOpen_annulusPhase`,
  `disjoint_sphere_inner_outer`, `nonempty_sphere_of_pos`, `frontier_annulusPhase`,
  `pmeInterface_of_pmePhase_eq_annulusPhase`, `sphere_inner_subset_filledBall`, and
  `pmeInterface_of_pmePhase_eq_filledBall`.

## Source correspondence

* Section 4.2 (`eq:waitingTime1`): `waitingTimeInit` and its nonnegativity, continuity, support,
  interface `{-π, 0}`, `C¹` pressure power, and vanishing Darcy interface velocity theorems.
* Section 4.2 (`eq:wTanalytic`, `fig:wt1D`): `analyticalWaitingTime` and its positivity,
  monotonicity, sharp enclosure on `[0, 1/4]`, and benchmark evaluations (`m ∈ {1, 3, 5, 7}`).
* Section 4.3 (`fig:coal`, `fig:vanish`): `fiveDisksPhase`, `fiveDisksWitness2D`,
  `isConnected_coalescedBall`, `annulusPhase`, `frontier_annulusPhase`, and
  `pmeInterface_of_pmePhase_eq_filledBall`.
-/

namespace Papers.arxiv_2501_03083

open Filter Set Topology

public section

/-! ### Section 4.2: Waiting Time Phenomena -/

section WaitingTime

private noncomputable def waitingTimeBase (γ x : ℝ) : ℝ :=
  (1 - γ) * Real.sin x ^ 2 + γ * Real.sin x ^ 4

private noncomputable def waitingTimeBaseDeriv (γ x : ℝ) : ℝ :=
  2 * (1 - γ) * Real.sin x * Real.cos x + 4 * γ * Real.sin x ^ 3 * Real.cos x

private lemma waitingTimeBase_nonneg {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (x : ℝ) :
    0 ≤ waitingTimeBase γ x := by
  unfold waitingTimeBase
  have h1γ : 0 ≤ 1 - γ := sub_nonneg.mpr hγ₁
  positivity

private lemma waitingTimeBase_pos_of_mem_Ioo {γ x : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hx : x ∈ Ioo (-Real.pi) 0) : 0 < waitingTimeBase γ x := by
  unfold waitingTimeBase
  have hsin_pos : 0 < Real.sin (-x) :=
    Real.sin_pos_of_pos_of_lt_pi (neg_pos.mpr hx.2) (neg_lt.mpr hx.1)
  rw [Real.sin_neg] at hsin_pos
  have hsin_ne : Real.sin x ≠ 0 := by linarith
  have h1 : 0 < (1 - γ) * Real.sin x ^ 2 := mul_pos (sub_pos.mpr hγ₁) (sq_pos_of_ne_zero hsin_ne)
  have h2 : 0 ≤ γ * Real.sin x ^ 4 := by positivity
  linarith

private lemma hasDerivAt_waitingTimeBase (γ x : ℝ) :
    HasDerivAt (waitingTimeBase γ) (waitingTimeBaseDeriv γ x) x := by
  have h2 : HasDerivAt (fun t ↦ Real.sin t ^ 2) (2 * Real.sin x ^ (2 - 1) * Real.cos x) x :=
    (Real.hasDerivAt_sin x).pow 2
  have h4 : HasDerivAt (fun t ↦ Real.sin t ^ 4) (4 * Real.sin x ^ (4 - 1) * Real.cos x) x :=
    (Real.hasDerivAt_sin x).pow 4
  convert (h2.const_mul (1 - γ)).add (h4.const_mul γ) using 1
  · ext t; dsimp [waitingTimeBase]
  · dsimp [waitingTimeBaseDeriv]; norm_num; ring

private lemma continuous_waitingTimeBaseDeriv (γ : ℝ) : Continuous (waitingTimeBaseDeriv γ) := by
  unfold waitingTimeBaseDeriv; fun_prop

/-- Aronson–Caffarelli–Kamin (1983) one-dimensional initial condition (`eq:waitingTime1`)
producing a stationary interface for a finite waiting time:
`u₀(x) = ((1 - γ) sin²(x) + γ sin⁴(x))^(1 / m)` on `[-π, 0]` and `0` on `ℝ \ [-π, 0]`. -/
@[expose] noncomputable def waitingTimeInit (m γ x : ℝ) : ℝ :=
  if x ∈ Icc (-Real.pi) 0 then
    ((1 - γ) * Real.sin x ^ 2 + γ * Real.sin x ^ 4) ^ (1 / m)
  else 0

/-- Definitional unfolding of `waitingTimeInit`. -/
theorem waitingTimeInit_def (m γ x : ℝ) :
    waitingTimeInit m γ x =
      if x ∈ Icc (-Real.pi) 0 then
        ((1 - γ) * Real.sin x ^ 2 + γ * Real.sin x ^ 4) ^ (1 / m)
      else 0 := rfl

/-- Evaluation of `waitingTimeInit` inside the support closure `[-π, 0]`. -/
@[simp, grind =]
theorem waitingTimeInit_of_mem_Icc {m γ x : ℝ} (hx : x ∈ Icc (-Real.pi) 0) :
    waitingTimeInit m γ x = ((1 - γ) * Real.sin x ^ 2 + γ * Real.sin x ^ 4) ^ (1 / m) :=
  ite_eq_left_iff.mpr fun h ↦ absurd hx h

/-- Evaluation of `waitingTimeInit` outside `[-π, 0]`. -/
@[simp, grind =]
theorem waitingTimeInit_of_notMem_Icc {m γ x : ℝ} (hx : x ∉ Icc (-Real.pi) 0) :
    waitingTimeInit m γ x = 0 :=
  ite_eq_right_iff.mpr fun h ↦ absurd h hx

/-- `waitingTimeInit` vanishes at the right interface endpoint `x = 0` when `0 < m`. -/
@[simp]
theorem waitingTimeInit_zero {m : ℝ} (hm : 0 < m) (γ : ℝ) :
    waitingTimeInit m γ 0 = 0 := by
  rw [waitingTimeInit_of_mem_Icc ⟨neg_nonpos.mpr Real.pi_pos.le, le_rfl⟩]
  simp [Real.zero_rpow (inv_ne_zero hm.ne')]

/-- `waitingTimeInit` vanishes at the left interface endpoint `x = -π` when `0 < m`. -/
@[simp]
theorem waitingTimeInit_neg_pi {m : ℝ} (hm : 0 < m) (γ : ℝ) :
    waitingTimeInit m γ (-Real.pi) = 0 := by
  rw [waitingTimeInit_of_mem_Icc ⟨le_rfl, neg_nonpos.mpr Real.pi_pos.le⟩]
  simp [Real.zero_rpow (inv_ne_zero hm.ne')]

/-- Nonnegativity of `waitingTimeInit m γ` everywhere on `ℝ` for `0 ≤ γ ≤ 1`. -/
theorem waitingTimeInit_nonneg {m γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (x : ℝ) :
    0 ≤ waitingTimeInit m γ x := by
  by_cases hx : x ∈ Icc (-Real.pi) 0
  · rw [waitingTimeInit_of_mem_Icc hx]
    exact Real.rpow_nonneg (waitingTimeBase_nonneg hγ₀ hγ₁ x) _
  · rw [waitingTimeInit_of_notMem_Icc hx]

/-- Global continuity of `waitingTimeInit m γ` on `ℝ` for `0 < m`. -/
theorem continuous_waitingTimeInit {m : ℝ} (hm : 0 < m) (γ : ℝ) :
    Continuous (waitingTimeInit m γ) := by
  have hfn : waitingTimeInit m γ =
      fun x ↦ if x ∈ Icc (-Real.pi) 0 then waitingTimeBase γ x ^ (1 / m) else 0 := rfl
  rw [hfn, ← continuousOn_univ]
  have hcont₁ : Continuous (fun x ↦ waitingTimeBase γ x ^ (1 / m)) := by
    refine Continuous.rpow_const ?_ (fun _ ↦ Or.inr (div_nonneg zero_le_one hm.le))
    unfold waitingTimeBase; fun_prop
  refine ContinuousOn.if (p := fun x ↦ x ∈ Icc (-Real.pi) 0) (fun x hx ↦ ?_)
    hcont₁.continuousOn continuous_const.continuousOn
  have hfr : x ∈ frontier (Icc (-Real.pi) 0) := hx.2
  rw [frontier_Icc (neg_nonpos.mpr Real.pi_pos.le)] at hfr
  rcases hfr with rfl | rfl <;>
    simp [waitingTimeBase, Real.zero_rpow (inv_ne_zero hm.ne')]

/-- The positive phase `pmePhase Set.univ (waitingTimeInit m γ)` is the open interval
`(-π, 0)` for `0 < m` and `0 ≤ γ < 1`. -/
theorem pmePhase_waitingTimeInit {m γ : ℝ} (hm : 0 < m) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    pmePhase Set.univ (waitingTimeInit m γ) = Ioo (-Real.pi) 0 := by
  ext x
  simp only [mem_pmePhase_iff, mem_univ, true_and, mem_Ioo]
  constructor
  · intro hpos
    by_cases hx : x ∈ Icc (-Real.pi) 0
    · rw [waitingTimeInit_of_mem_Icc hx] at hpos
      have hbase_pos : 0 < waitingTimeBase γ x := by
        by_contra hle; push Not at hle
        have hzero : waitingTimeBase γ x = 0 :=
          le_antisymm hle (waitingTimeBase_nonneg hγ₀ hγ₁.le x)
        have hpow : waitingTimeBase γ x ^ (1 / m) = 0 := by
          rw [hzero, one_div]; exact Real.zero_rpow (inv_ne_zero hm.ne')
        exact lt_irrefl 0 (hpow ▸ hpos)
      refine ⟨lt_of_le_of_ne hx.1 ?_, lt_of_le_of_ne hx.2 ?_⟩
      · rintro rfl; simp [waitingTimeBase] at hbase_pos
      · rintro rfl; simp [waitingTimeBase] at hbase_pos
    · rw [waitingTimeInit_of_notMem_Icc hx] at hpos; exact absurd hpos (lt_irrefl 0)
  · intro hx
    rw [waitingTimeInit_of_mem_Icc (Ioo_subset_Icc_self hx)]
    exact Real.rpow_pos_of_pos (waitingTimeBase_pos_of_mem_Ioo hγ₀ hγ₁ hx) _

/-- The open support `Function.support (waitingTimeInit m γ)` equals `(-π, 0)` for `0 < m`
and `0 ≤ γ < 1`. -/
theorem support_waitingTimeInit {m γ : ℝ} (hm : 0 < m) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    Function.support (waitingTimeInit m γ) = Ioo (-Real.pi) 0 := by
  rw [← pmePhase_waitingTimeInit hm hγ₀ hγ₁]
  ext x
  simp only [Function.mem_support, ne_eq, mem_pmePhase_iff, mem_univ, true_and]
  exact ⟨fun hne ↦ lt_of_le_of_ne (waitingTimeInit_nonneg hγ₀ hγ₁.le x) (Ne.symm hne), ne_of_gt⟩

/-- The initial free boundary `pmeInterface Set.univ (waitingTimeInit m γ)` consists of the two
endpoints `{-π, 0}` for `0 < m` and `0 ≤ γ < 1`. -/
theorem pmeInterface_waitingTimeInit {m γ : ℝ} (hm : 0 < m) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    pmeInterface Set.univ (waitingTimeInit m γ) = {-Real.pi, 0} := by
  rw [pmeInterface_def, pmePhase_waitingTimeInit hm hγ₀ hγ₁,
    frontier_Ioo (neg_lt_zero.mpr Real.pi_pos)]

/-- Raising `waitingTimeInit m γ x` to the `m`-th power recovers `(1 - γ) sin²(x) + γ sin⁴(x)` on
`[-π, 0]` when `0 < m` and `0 ≤ γ ≤ 1`. -/
theorem waitingTimeInit_rpow_eq_of_mem_Icc {m γ x : ℝ} (hm : 0 < m) (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    (hx : x ∈ Icc (-Real.pi) 0) :
    waitingTimeInit m γ x ^ m = (1 - γ) * Real.sin x ^ 2 + γ * Real.sin x ^ 4 := by
  rw [waitingTimeInit_of_mem_Icc hx]
  have hbase : 0 ≤ (1 - γ) * Real.sin x ^ 2 + γ * Real.sin x ^ 4 :=
    waitingTimeBase_nonneg hγ₀ hγ₁ x
  rw [← Real.rpow_mul hbase, one_div_mul_cancel hm.ne', Real.rpow_one]

/-- Global formula for `waitingTimeInit m γ x ^ m` on `ℝ` when `0 < m` and `0 ≤ γ ≤ 1`. -/
theorem waitingTimeInit_rpow_eq {m γ : ℝ} (hm : 0 < m) (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (x : ℝ) :
    waitingTimeInit m γ x ^ m =
      if x ∈ Icc (-Real.pi) 0 then
        (1 - γ) * Real.sin x ^ 2 + γ * Real.sin x ^ 4
      else 0 := by
  by_cases hx : x ∈ Icc (-Real.pi) 0
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hx h,
      waitingTimeInit_rpow_eq_of_mem_Icc hm hγ₀ hγ₁ hx]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx, waitingTimeInit_of_notMem_Icc hx,
      Real.zero_rpow hm.ne']

private lemma hasDerivAt_waitingTimeInit_rpow {m γ : ℝ} (hm : 0 < m) (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    (x : ℝ) :
    HasDerivAt (fun y ↦ waitingTimeInit m γ y ^ m)
      (if x ∈ Icc (-Real.pi) 0 then waitingTimeBaseDeriv γ x else 0) x := by
  have hfn : (fun y ↦ waitingTimeInit m γ y ^ m) =
      fun y ↦ if y ∈ Icc (-Real.pi) 0 then waitingTimeBase γ y else 0 :=
    funext (waitingTimeInit_rpow_eq hm hγ₀ hγ₁)
  rw [hfn]
  by_cases hx_in : x ∈ Ioo (-Real.pi) 0
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd (Ioo_subset_Icc_self hx_in) h]
    refine (hasDerivAt_waitingTimeBase γ x).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds hx_in] with y hy
    exact ite_eq_left_iff.mpr fun h ↦ absurd (Ioo_subset_Icc_self hy) h
  · by_cases hx_lt : x < -Real.pi
    · have hnot : x ∉ Icc (-Real.pi) 0 := fun h ↦ not_lt_of_ge h.1 hx_lt
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
      refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Iio.mem_nhds hx_lt] with y hy
      exact ite_eq_right_iff.mpr fun h ↦ False.elim (not_lt_of_ge h.1 hy)
    · by_cases hx_gt : 0 < x
      · have hnot : x ∉ Icc (-Real.pi) 0 := fun h ↦ not_lt_of_ge h.2 hx_gt
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
        refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_
        filter_upwards [isOpen_Ioi.mem_nhds hx_gt] with y hy
        exact ite_eq_right_iff.mpr fun h ↦ False.elim (not_lt_of_ge h.2 hy)
      · have hx_end : x = -Real.pi ∨ x = 0 := by
          simp only [mem_Ioo, not_and_or, not_lt] at hx_in hx_lt hx_gt
          rcases hx_in with h1 | h2
          · exact Or.inl (le_antisymm h1 hx_lt)
          · exact Or.inr (le_antisymm hx_gt h2)
        have hd_zero : (if x ∈ Icc (-Real.pi) 0 then waitingTimeBaseDeriv γ x else 0) = 0 := by
          rcases hx_end with rfl | rfl <;> simp [waitingTimeBaseDeriv]
        rw [hd_zero, hasDerivAt_iff_tendsto_slope_zero]
        have hbase_d : HasDerivAt (waitingTimeBase γ) 0 x := by
          rcases hx_end with rfl | rfl
          · simpa [waitingTimeBaseDeriv] using hasDerivAt_waitingTimeBase γ (-Real.pi)
          · simpa [waitingTimeBaseDeriv] using hasDerivAt_waitingTimeBase γ 0
        have hbase_t : Tendsto (fun t : ℝ ↦ t⁻¹ • (waitingTimeBase γ (x + t) - waitingTimeBase γ x))
            (𝓝[≠] 0) (𝓝 0) :=
          hasDerivAt_iff_tendsto_slope_zero.mp hbase_d
        have hfx : (if x ∈ Icc (-Real.pi) 0 then waitingTimeBase γ x else 0) = 0 := by
          rcases hx_end with rfl | rfl <;> simp [waitingTimeBase]
        have hbx : waitingTimeBase γ x = 0 := by
          rcases hx_end with rfl | rfl <;> simp [waitingTimeBase]
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun t ↦ ?_)
          (tendsto_zero_iff_norm_tendsto_zero.mp hbase_t)
        rw [hfx, hbx, sub_zero, sub_zero]
        by_cases ht : x + t ∈ Icc (-Real.pi) 0
        · simp [ht]
        · simp only [ht, ↓reduceIte, smul_zero, norm_zero]
          exact norm_nonneg (t⁻¹ • waitingTimeBase γ (x + t))

/-- The pressure power `x ↦ waitingTimeInit m γ x ^ m` is globally `C¹` on `ℝ` for `0 < m` and
`0 ≤ γ ≤ 1`. -/
theorem contDiff_one_waitingTimeInit_rpow {m γ : ℝ} (hm : 0 < m) (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) :
    ContDiff ℝ 1 (fun x ↦ waitingTimeInit m γ x ^ m) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x ↦ (hasDerivAt_waitingTimeInit_rpow hm hγ₀ hγ₁ x).differentiableAt, ?_⟩
  have hderiv : deriv (fun x ↦ waitingTimeInit m γ x ^ m) =
      fun x ↦ if x ∈ Icc (-Real.pi) 0 then waitingTimeBaseDeriv γ x else 0 :=
    funext fun x ↦ (hasDerivAt_waitingTimeInit_rpow hm hγ₀ hγ₁ x).deriv
  rw [hderiv, ← continuousOn_univ]
  refine ContinuousOn.if (p := fun x ↦ x ∈ Icc (-Real.pi) 0) (fun x hx ↦ ?_)
    (continuous_waitingTimeBaseDeriv γ).continuousOn continuous_const.continuousOn
  have hfr : x ∈ frontier (Icc (-Real.pi) 0) := hx.2
  rw [frontier_Icc (neg_nonpos.mpr Real.pi_pos.le)] at hfr
  rcases hfr with rfl | rfl <;> simp [waitingTimeBaseDeriv]

/-- Vanishing derivative of `waitingTimeInit m γ ^ m` at the right interface endpoint `0`. -/
theorem deriv_waitingTimeInit_rpow_zero {m γ : ℝ} (hm : 0 < m) (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) :
    deriv (fun x ↦ waitingTimeInit m γ x ^ m) 0 = 0 := by
  rw [(hasDerivAt_waitingTimeInit_rpow hm hγ₀ hγ₁ 0).deriv]; simp [waitingTimeBaseDeriv]

/-- Vanishing derivative of `waitingTimeInit m γ ^ m` at the left interface endpoint `-π`. -/
theorem deriv_waitingTimeInit_rpow_neg_pi {m γ : ℝ} (hm : 0 < m) (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) :
    deriv (fun x ↦ waitingTimeInit m γ x ^ m) (-Real.pi) = 0 := by
  rw [(hasDerivAt_waitingTimeInit_rpow hm hγ₀ hγ₁ (-Real.pi)).deriv]; simp [waitingTimeBaseDeriv]

/-- Vanishing initial Darcy interface velocity at both interface points `x₀ ∈ {-π, 0}` of the
Aronson–Caffarelli–Kamin waiting-time profile `waitingTimeInit m γ` (`0 < m`, `0 ≤ γ < 1`). -/
theorem waitingTimeInit_darcyVelocity_tendsto_zero (κ : ℝ) {m γ : ℝ} (hm : 0 < m)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {x₀ : ℝ}
    (hx₀ : x₀ ∈ pmeInterface Set.univ (waitingTimeInit m γ)) :
    (𝓝[pmePhase Set.univ (waitingTimeInit m γ)] x₀).NeBot ∧
      Tendsto (darcyVelocity κ m (waitingTimeInit m γ))
        (𝓝[pmePhase Set.univ (waitingTimeInit m γ)] x₀) (𝓝 0) := by
  have hcd := contDiff_one_waitingTimeInit_rpow hm hγ₀ hγ₁.le
  have hgrad_eq : gradient (fun y ↦ waitingTimeInit m γ y ^ m) =
      deriv (fun y ↦ waitingTimeInit m γ y ^ m) := by
    funext y; simp [gradient_eq_deriv]
  refine waitingTime_of_continuousAt_gradient_rpow κ m hx₀ ?_ ?_
  · rw [hgrad_eq]; exact ((contDiff_one_iff_deriv.mp hcd).2).continuousAt
  · intro x hx
    rw [pmeInterface_waitingTimeInit hm hγ₀ hγ₁, mem_insert_iff, mem_singleton_iff] at hx
    rw [hgrad_eq]
    rcases hx with rfl | rfl
    · exact deriv_waitingTimeInit_rpow_neg_pi hm hγ₀ hγ₁.le
    · exact deriv_waitingTimeInit_rpow_zero hm hγ₀ hγ₁.le

/-- Analytical waiting time `t_w(m, γ) = 1 / (2 (m + 2) (1 - γ))` (`eq:wTanalytic`, valid for
`γ ∈ [0, 1 / 4]`) before the interface `Γ(u(t))` of `waitingTimeInit m γ` starts moving. -/
@[expose] noncomputable def analyticalWaitingTime (m γ : ℝ) : ℝ :=
  1 / (2 * (m + 2) * (1 - γ))

/-- Definitional unfolding of `analyticalWaitingTime`. -/
@[simp, grind =]
theorem analyticalWaitingTime_def (m γ : ℝ) :
    analyticalWaitingTime m γ = 1 / (2 * (m + 2) * (1 - γ)) := rfl

/-- Positivity of the analytical waiting time for `0 < m` and `γ < 1`. -/
theorem analyticalWaitingTime_pos {m γ : ℝ} (hm : 0 < m) (hγ : γ < 1) :
    0 < analyticalWaitingTime m γ := by
  rw [analyticalWaitingTime_def]
  have hm2 : 0 < m + 2 := by linarith
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ
  positivity

/-- For fixed `γ < 1`, `analyticalWaitingTime m γ` is strictly decreasing in `m > 0`. -/
theorem strictAntiOn_analyticalWaitingTime_left {γ : ℝ} (hγ : γ < 1) :
    StrictAntiOn (fun m ↦ analyticalWaitingTime m γ) (Ioi 0) := by
  intro m₁ hm₁ m₂ _ hm₁₂
  simp only [analyticalWaitingTime_def]
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ
  have hd₁ : 0 < 2 * (m₁ + 2) * (1 - γ) := by
    have : 0 < m₁ + 2 := by linarith [show 0 < m₁ from hm₁]
    positivity
  exact one_div_lt_one_div_of_lt hd₁ (by nlinarith)

/-- For fixed `m > 0`, `analyticalWaitingTime m γ` is strictly increasing in `γ` on `[0, 1/4]`. -/
theorem strictMonoOn_analyticalWaitingTime_right {m : ℝ} (hm : 0 < m) :
    StrictMonoOn (analyticalWaitingTime m) (Icc 0 (1 / 4)) := by
  intro γ₁ _ γ₂ hγ₂ hγ₁₂
  simp only [analyticalWaitingTime_def]
  have hm2 : 0 < m + 2 := by linarith
  have h1γ₂ : 0 < 1 - γ₂ := by linarith [hγ₂.2]
  have hd₂ : 0 < 2 * (m + 2) * (1 - γ₂) := by positivity
  exact one_div_lt_one_div_of_lt hd₂ (by nlinarith)

/-- Lower bound `1 / (2 (m + 2)) ≤ t_w(m, γ)` for `0 < m` and `0 ≤ γ < 1`. -/
theorem one_div_two_mul_le_analyticalWaitingTime {m γ : ℝ} (hm : 0 < m) (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) : 1 / (2 * (m + 2)) ≤ analyticalWaitingTime m γ := by
  rw [analyticalWaitingTime_def]
  have hm2 : 0 < m + 2 := by linarith
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hd : 0 < 2 * (m + 2) * (1 - γ) := by positivity
  exact one_div_le_one_div_of_le hd (by nlinarith)

/-- Upper bound `t_w(m, γ) ≤ 2 / (3 (m + 2))` across the analytical validity regime
`γ ≤ 1 / 4` (`0 < m`). -/
theorem analyticalWaitingTime_le_two_div_three_mul {m γ : ℝ} (hm : 0 < m) (hγ₁ : γ ≤ 1 / 4) :
    analyticalWaitingTime m γ ≤ 2 / (3 * (m + 2)) := by
  rw [analyticalWaitingTime_def]
  have hm2 : 0 < m + 2 := by linarith
  have hd : 0 < 2 * (m + 2) * (1 - γ) := by
    have : 0 < 1 - γ := by linarith
    positivity
  rw [div_le_div_iff₀ hd (by positivity)]
  nlinarith

/-- Exact analytical waiting time `t_w(1, 0.05) = 10 / 57` for `m = 1` (`fig:wt1D`). -/
theorem analyticalWaitingTime_one_benchmark : analyticalWaitingTime 1 (1 / 20) = 10 / 57 := by
  rw [analyticalWaitingTime_def]; norm_num

/-- Exact analytical waiting time `t_w(3, 0.05) = 2 / 19` for `m = 3` (`fig:wt1D`). -/
theorem analyticalWaitingTime_three_benchmark : analyticalWaitingTime 3 (1 / 20) = 2 / 19 := by
  rw [analyticalWaitingTime_def]; norm_num

/-- Exact analytical waiting time `t_w(5, 0.05) = 10 / 133` for `m = 5` (`fig:wt1D`). -/
theorem analyticalWaitingTime_five_benchmark : analyticalWaitingTime 5 (1 / 20) = 10 / 133 := by
  rw [analyticalWaitingTime_def]; norm_num

/-- Exact analytical waiting time `t_w(7, 0.05) = 10 / 171` for `m = 7` (`fig:wt1D`). -/
theorem analyticalWaitingTime_seven_benchmark : analyticalWaitingTime 7 (1 / 20) = 10 / 171 := by
  rw [analyticalWaitingTime_def]; norm_num

end WaitingTime

/-! ### Section 4.3: Interface Topology Changes -/

section InterfaceTopology

/-- Positive phase consisting of the union of five open balls `⋃ i : Fin 5, B(c i, r i)` modeling
the initial multi-disk configuration in the coalescence experiment (`fig:coal`). -/
@[expose] noncomputable def fiveDisksPhase {d : ℕ} (c : Fin 5 → EuclideanSpace ℝ (Fin d))
    (r : Fin 5 → ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  ⋃ i : Fin 5, Metric.ball (c i) (r i)

/-- Definitional unfolding of `fiveDisksPhase`. -/
theorem fiveDisksPhase_def {d : ℕ} (c : Fin 5 → EuclideanSpace ℝ (Fin d)) (r : Fin 5 → ℝ) :
    fiveDisksPhase c r = ⋃ i : Fin 5, Metric.ball (c i) (r i) := rfl

/-- Membership characterization for `fiveDisksPhase`. -/
@[simp, grind =]
theorem mem_fiveDisksPhase_iff {d : ℕ} {c : Fin 5 → EuclideanSpace ℝ (Fin d)} {r : Fin 5 → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ fiveDisksPhase c r ↔ ∃ i : Fin 5, x ∈ Metric.ball (c i) (r i) := by
  simp [fiveDisksPhase_def]

/-- `fiveDisksPhase c r` is open in `EuclideanSpace ℝ (Fin d)`. -/
theorem isOpen_fiveDisksPhase {d : ℕ} (c : Fin 5 → EuclideanSpace ℝ (Fin d)) (r : Fin 5 → ℝ) :
    IsOpen (fiveDisksPhase c r) :=
  isOpen_iUnion fun _ ↦ Metric.isOpen_ball

/-- Strict center-separation `r i + r j < dist (c i) (c j)` implies pairwise disjointness of the
five closed balls `Metric.closedBall (c i) (r i)`. -/
theorem pairwise_disjoint_closedBall_of_lt_dist {d : ℕ}
    {c : Fin 5 → EuclideanSpace ℝ (Fin d)} {r : Fin 5 → ℝ}
    (hsep : ∀ i j : Fin 5, i ≠ j → r i + r j < dist (c i) (c j)) :
    Pairwise fun i j ↦
      Disjoint (Metric.closedBall (c i) (r i)) (Metric.closedBall (c j) (r j)) := by
  intro i j hij
  rw [disjoint_left]
  intro x hxi hxj
  have h1 : dist (c i) x ≤ r i := by rw [dist_comm]; exact Metric.mem_closedBall.mp hxi
  have h2 : dist x (c j) ≤ r j := Metric.mem_closedBall.mp hxj
  exact not_lt_of_ge ((dist_triangle (c i) x (c j)).trans (add_le_add h1 h2)) (hsep i j hij)

/-- The topological frontier of a positive-radius open ball `Metric.ball c r` in
`EuclideanSpace ℝ (Fin d)` equals the sphere `Metric.sphere c r`. -/
theorem frontier_ball_eq_sphere {d : ℕ} (c : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) :
    frontier (Metric.ball c r) = Metric.sphere c r := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hball : Metric.ball c r = univ := by ext x; simp [Subsingleton.elim x c, hr]
    have hsph : Metric.sphere c r = ∅ := by ext x; simp [Subsingleton.elim x c, hr.ne]
    rw [hball, hsph, frontier_univ]
  · have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    rw [frontier, closure_ball c hr.ne', Metric.isOpen_ball.interior_eq]
    ext x; simp

/-- When the five closed balls `Metric.closedBall (c i) (r i)` are pairwise disjoint and have
positive radii, the frontier of `fiveDisksPhase c r` is the union of the five spheres
`⋃ i : Fin 5, Metric.sphere (c i) (r i)`. -/
theorem frontier_fiveDisksPhase_eq_iUnion_sphere {d : ℕ}
    {c : Fin 5 → EuclideanSpace ℝ (Fin d)} {r : Fin 5 → ℝ} (hr : ∀ i, 0 < r i)
    (hdisj : Pairwise fun i j ↦
      Disjoint (Metric.closedBall (c i) (r i)) (Metric.closedBall (c j) (r j))) :
    frontier (fiveDisksPhase c r) = ⋃ i : Fin 5, Metric.sphere (c i) (r i) := by
  have hcl : closure (fiveDisksPhase c r) = ⋃ i : Fin 5, Metric.closedBall (c i) (r i) := by
    have hunion : fiveDisksPhase c r = ⋃ i ∈ (univ : Set (Fin 5)), Metric.ball (c i) (r i) := by
      simp [fiveDisksPhase_def]
    rw [hunion, finite_univ.closure_biUnion]
    ext x
    simp only [mem_iUnion, mem_univ, exists_prop, true_and]
    refine exists_congr fun i ↦ ?_
    rw [closure_eq_self_union_frontier, frontier_ball_eq_sphere (c i) (hr i)]
    simp [le_iff_eq_or_lt]
  rw [frontier, hcl, (isOpen_fiveDisksPhase c r).interior_eq, fiveDisksPhase_def]
  ext x
  simp only [Set.mem_sdiff, mem_iUnion, Metric.mem_closedBall, Metric.mem_ball, not_exists, not_lt,
    Metric.mem_sphere]
  constructor
  · rintro ⟨⟨i, hle⟩, hge⟩; exact ⟨i, le_antisymm hle (hge i)⟩
  · rintro ⟨i, heq⟩
    refine ⟨⟨i, heq.le⟩, fun j ↦ ?_⟩
    by_cases hij : i = j
    · subst hij; exact heq.ge
    · by_contra hlt; push Not at hlt
      exact disjoint_left.mp (hdisj hij) (Metric.mem_closedBall.mpr heq.le)
        (Metric.mem_closedBall.mpr hlt.le)

/-- If `u` has positive phase `fiveDisksPhase c r` on `Set.univ` with pairwise disjoint closed
balls of positive radii, its sharp interface `pmeInterface Set.univ u` consists of the five
non-intersecting spheres `⋃ i : Fin 5, Metric.sphere (c i) (r i)`. -/
theorem pmeInterface_of_pmePhase_eq_fiveDisksPhase {d : ℕ}
    {c : Fin 5 → EuclideanSpace ℝ (Fin d)} {r : Fin 5 → ℝ} (hr : ∀ i, 0 < r i)
    (hdisj : Pairwise fun i j ↦
      Disjoint (Metric.closedBall (c i) (r i)) (Metric.closedBall (c j) (r j)))
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : pmePhase Set.univ u = fiveDisksPhase c r) :
    pmeInterface Set.univ u = ⋃ i : Fin 5, Metric.sphere (c i) (r i) := by
  rw [pmeInterface_def, hu, frontier_fiveDisksPhase_eq_iUnion_sphere hr hdisj]

/-- A five-disk phase with positive radii and pairwise disjoint open balls is disconnected
(before coalescence). -/
theorem not_isConnected_fiveDisksPhase {d : ℕ}
    {c : Fin 5 → EuclideanSpace ℝ (Fin d)} {r : Fin 5 → ℝ} (hr : ∀ i, 0 < r i)
    (hdisj : Pairwise fun i j ↦
      Disjoint (Metric.ball (c i) (r i)) (Metric.ball (c j) (r j))) :
    ¬ IsConnected (fiveDisksPhase c r) := by
  intro hconn
  let U : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball (c 0) (r 0)
  let V : Set (EuclideanSpace ℝ (Fin d)) :=
    ⋃ i : {i : Fin 5 // i ≠ 0}, Metric.ball (c i.1) (r i.1)
  have hU : IsOpen U := Metric.isOpen_ball
  have hV : IsOpen V := isOpen_iUnion fun _ ↦ Metric.isOpen_ball
  have hdisjUV : Disjoint U V := by
    rw [disjoint_left]
    intro x hxU hxV
    rcases mem_iUnion.mp hxV with ⟨⟨i, hi⟩, hxi⟩
    exact disjoint_left.mp (hdisj hi.symm) hxU hxi
  have hsub : fiveDisksPhase c r ⊆ U ∪ V := by
    intro x hx
    rcases mem_fiveDisksPhase_iff.mp hx with ⟨i, hxi⟩
    by_cases hi : i = 0
    · subst hi; exact Or.inl hxi
    · exact Or.inr (mem_iUnion.mpr ⟨⟨i, hi⟩, hxi⟩)
  rcases hconn.2.subset_or_subset hU hV hdisjUV hsub with h_sub_U | h_sub_V
  · have hc1 : c 1 ∈ fiveDisksPhase c r :=
      mem_fiveDisksPhase_iff.mpr ⟨1, Metric.mem_ball_self (hr 1)⟩
    have h10 : (1 : Fin 5) ≠ 0 := by decide
    exact disjoint_left.mp hdisjUV (h_sub_U hc1)
      (mem_iUnion.mpr ⟨⟨1, h10⟩, Metric.mem_ball_self (hr 1)⟩)
  · have hc0 : c 0 ∈ fiveDisksPhase c r :=
      mem_fiveDisksPhase_iff.mpr ⟨0, Metric.mem_ball_self (hr 0)⟩
    exact disjoint_left.mp hdisjUV (Metric.mem_ball_self (hr 0)) (h_sub_V hc0)

/-- After coalescence into a single positive-radius ball `Metric.ball c R`, the positive phase is
connected (and its interface is the single sphere `Metric.sphere c R`). -/
theorem isConnected_coalescedBall {d : ℕ} (c : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 < R) :
    IsConnected (Metric.ball c R) :=
  (convex_ball c R).isConnected (Metric.nonempty_ball.mpr hR)

/-- Concrete two-dimensional five-disk witness (`d = 2`, centers `(0, 0)` and `(±4, 0), (0, ±4)`,
radii `1`) illustrating disconnected five-component initial support and five disjoint boundary
circles in `fig:coal`. -/
theorem fiveDisksWitness2D :
    ∃ (c : Fin 5 → EuclideanSpace ℝ (Fin 2)) (r : Fin 5 → ℝ),
      (∀ i, 0 < r i) ∧
      (Pairwise fun i j ↦
        Disjoint (Metric.closedBall (c i) (r i)) (Metric.closedBall (c j) (r j))) ∧
      ¬ IsConnected (fiveDisksPhase c r) ∧
      frontier (fiveDisksPhase c r) = ⋃ i : Fin 5, Metric.sphere (c i) (r i) := by
  let p : Fin 5 → ℝ × ℝ := ![ (0, 0), (4, 0), (-4, 0), (0, 4), (0, -4) ]
  let c : Fin 5 → EuclideanSpace ℝ (Fin 2) :=
    fun i ↦ (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![ (p i).1, (p i).2 ]
  let r : Fin 5 → ℝ := fun _ ↦ 1
  have hr : ∀ i, 0 < r i := fun _ ↦ zero_lt_one
  have hsep : ∀ i j : Fin 5, i ≠ j → r i + r j < dist (c i) (c j) := by
    intro i j hij
    have hsq : (2 : ℝ) ^ 2 < dist (c i) (c j) ^ 2 := by
      rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
        Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> simp_all [c, p, Real.dist_eq] <;> norm_num
    have hlt : (2 : ℝ) < dist (c i) (c j) := by nlinarith [dist_nonneg (x := c i) (y := c j)]
    dsimp [r]; linarith
  have hdisj_cl := pairwise_disjoint_closedBall_of_lt_dist hsep
  have hdisj_op : Pairwise fun i j ↦ Disjoint (Metric.ball (c i) (r i)) (Metric.ball (c j) (r j)) :=
    fun i j hij ↦ (hdisj_cl hij).mono Metric.ball_subset_closedBall Metric.ball_subset_closedBall
  exact ⟨c, r, hr, hdisj_cl, not_isConnected_fiveDisksPhase hr hdisj_op,
    frontier_fiveDisksPhase_eq_iUnion_sphere hr hdisj_cl⟩

/-- Open annular positive phase `B(0, R₂) \ closedBall(0, R₁)` in `EuclideanSpace ℝ (Fin d)`
modeling the initial support in the vanishing inner-boundary experiment (`fig:vanish`). -/
@[expose] noncomputable def annulusPhase {d : ℕ} (R₁ R₂ : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  Metric.ball 0 R₂ \ Metric.closedBall 0 R₁

/-- Definitional unfolding of `annulusPhase`. -/
theorem annulusPhase_def {d : ℕ} (R₁ R₂ : ℝ) :
    annulusPhase (d := d) R₁ R₂ = Metric.ball 0 R₂ \ Metric.closedBall 0 R₁ := rfl

/-- Membership characterization `x ∈ annulusPhase R₁ R₂ ↔ R₁ < ‖x‖ ∧ ‖x‖ < R₂`. -/
@[simp, grind =]
theorem mem_annulusPhase_iff {d : ℕ} {R₁ R₂ : ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ annulusPhase R₁ R₂ ↔ R₁ < ‖x‖ ∧ ‖x‖ < R₂ := by
  simp [annulusPhase_def, dist_zero_right, and_comm]

/-- `annulusPhase R₁ R₂` is open in `EuclideanSpace ℝ (Fin d)`. -/
theorem isOpen_annulusPhase {d : ℕ} (R₁ R₂ : ℝ) : IsOpen (annulusPhase (d := d) R₁ R₂) :=
  Metric.isOpen_ball.sdiff Metric.isClosed_closedBall

/-- For `R₁ < R₂`, the inner sphere `Metric.sphere 0 R₁` and outer sphere `Metric.sphere 0 R₂` are
disjoint. -/
theorem disjoint_sphere_inner_outer {d : ℕ} {R₁ R₂ : ℝ} (hR : R₁ < R₂) :
    Disjoint (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) R₁) (Metric.sphere 0 R₂) := by
  rw [disjoint_left]
  intro x hx₁ hx₂
  rw [Metric.mem_sphere, dist_zero_right] at hx₁ hx₂
  linarith

/-- In positive dimension `1 ≤ d`, every positive-radius sphere `Metric.sphere 0 R` is nonempty. -/
theorem nonempty_sphere_of_pos {d : ℕ} (hd : 1 ≤ d) {R : ℝ} (hR : 0 < R) :
    (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) R).Nonempty := by
  let v : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
  have hv : ‖v‖ = 1 := by simp [v]
  refine ⟨R • v, ?_⟩
  rw [Metric.mem_sphere, dist_zero_right, norm_smul, hv, Real.norm_of_nonneg hR.le, mul_one]

/-- For `0 < R₁ < R₂`, the topological frontier of `annulusPhase R₁ R₂` is the disjoint union of
the inner sphere `Metric.sphere 0 R₁` and outer sphere `Metric.sphere 0 R₂` (`fig:vanish`). -/
theorem frontier_annulusPhase {d : ℕ} {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR₁₂ : R₁ < R₂) :
    frontier (annulusPhase (d := d) R₁ R₂) = Metric.sphere 0 R₁ ∪ Metric.sphere 0 R₂ := by
  have hcl : closure (annulusPhase (d := d) R₁ R₂) =
      {x : EuclideanSpace ℝ (Fin d) | R₁ ≤ ‖x‖ ∧ ‖x‖ ≤ R₂} := by
    apply Subset.antisymm
    · refine closure_minimal (fun x hx ↦ ?_) ((isClosed_Icc (a := R₁) (b := R₂)).preimage
        continuous_norm)
      rcases mem_annulusPhase_iff.mp hx with ⟨h1, h2⟩
      exact ⟨h1.le, h2.le⟩
    · intro x hx
      rcases hx with ⟨hx₁, hx₂⟩
      have hx_norm_pos : 0 < ‖x‖ := lt_of_lt_of_le hR₁ hx₁
      let m : ℝ := (R₁ + R₂) / 2
      have hm₁ : R₁ < m := by dsimp [m]; linarith
      have hm₂ : m < R₂ := by dsimp [m]; linarith
      let t : ℕ → ℝ := fun n ↦ (1 - (n + 2 : ℝ)⁻¹) * ‖x‖ + (n + 2 : ℝ)⁻¹ * m
      let seq : ℕ → EuclideanSpace ℝ (Fin d) := fun n ↦ (t n / ‖x‖) • x
      have hn_bounds : ∀ n : ℕ, 0 < (n + 2 : ℝ)⁻¹ ∧ (n + 2 : ℝ)⁻¹ < 1 := by
        intro n
        refine ⟨by positivity, ?_⟩
        rw [inv_lt_one_iff₀]; right; linarith [Nat.cast_nonneg (α := ℝ) n]
      have hseq_mem : ∀ n, seq n ∈ annulusPhase (d := d) R₁ R₂ := by
        intro n
        rcases hn_bounds n with ⟨hn_pos, hn_lt⟩
        have ht_pos : 0 < t n := by dsimp [t]; nlinarith
        rw [mem_annulusPhase_iff]
        have hnorm : ‖seq n‖ = t n := by
          dsimp [seq]
          rw [norm_smul, Real.norm_of_nonneg (div_nonneg ht_pos.le hx_norm_pos.le),
            div_mul_cancel₀ _ hx_norm_pos.ne']
        rw [hnorm]; dsimp [t]
        constructor <;> nlinarith
      have hlim_t : Tendsto t atTop (𝓝 ‖x‖) := by
        have hinv : Tendsto (fun n : ℕ ↦ (n + 2 : ℝ)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        have h1 : Tendsto (fun n : ℕ ↦ (1 - (n + 2 : ℝ)⁻¹) * ‖x‖ + (n + 2 : ℝ)⁻¹ * m)
            atTop (𝓝 ((1 - 0) * ‖x‖ + 0 * m)) :=
          ((tendsto_const_nhds.sub hinv).mul tendsto_const_nhds).add (hinv.mul tendsto_const_nhds)
        simpa [t] using h1
      have hlim_seq : Tendsto seq atTop (𝓝 x) := by
        have hsc : Tendsto (fun n : ℕ ↦ t n / ‖x‖) atTop (𝓝 (‖x‖ / ‖x‖)) := hlim_t.div_const ‖x‖
        rw [div_self hx_norm_pos.ne'] at hsc
        simpa [seq] using hsc.smul (tendsto_const_nhds (x := x))
      exact mem_closure_of_tendsto hlim_seq (Eventually.of_forall hseq_mem)
  change closure (annulusPhase (d := d) R₁ R₂) \ interior (annulusPhase (d := d) R₁ R₂) = _
  rw [hcl, (isOpen_annulusPhase (d := d) R₁ R₂).interior_eq]
  ext x
  simp only [Set.mem_sdiff, mem_ofPred_eq, mem_annulusPhase_iff, not_and_or, not_lt, mem_union,
    Metric.mem_sphere, dist_zero_right]
  constructor
  · rintro ⟨⟨h1, h2⟩, hnot | hnot⟩
    · exact Or.inl (le_antisymm hnot h1)
    · exact Or.inr (le_antisymm h2 hnot)
  · rintro (rfl | rfl)
    · exact ⟨⟨le_rfl, hR₁₂.le⟩, Or.inl le_rfl⟩
    · exact ⟨⟨hR₁₂.le, le_rfl⟩, Or.inr le_rfl⟩

/-- If `u` has annular positive phase `annulusPhase R₁ R₂` (`0 < R₁ < R₂`) on `Set.univ`, its
interface `pmeInterface Set.univ u` consists of the two disjoint spheres
`Metric.sphere 0 R₁ ∪ Metric.sphere 0 R₂`. -/
theorem pmeInterface_of_pmePhase_eq_annulusPhase {d : ℕ} {R₁ R₂ : ℝ} (hR₁ : 0 < R₁)
    (hR₁₂ : R₁ < R₂) {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : pmePhase Set.univ u = annulusPhase R₁ R₂) :
    pmeInterface Set.univ u = Metric.sphere 0 R₁ ∪ Metric.sphere 0 R₂ := by
  rw [pmeInterface_def, hu, frontier_annulusPhase hR₁ hR₁₂]

/-- For `R₁ < R₂`, the former inner interface `Metric.sphere 0 R₁` lies strictly inside the
condensed support `Metric.ball 0 R₂`. -/
theorem sphere_inner_subset_filledBall {d : ℕ} {R₁ R₂ : ℝ} (hR₁₂ : R₁ < R₂) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) R₁ ⊆ Metric.ball 0 R₂ := by
  intro x hx
  rw [Metric.mem_sphere] at hx
  rw [Metric.mem_ball, hx]
  exact hR₁₂

/-- After the inner boundary vanishes and the positive phase condenses to the filled ball
`Metric.ball 0 R₂` (`0 < R₂`), the interface `pmeInterface Set.univ u` reduces to the single outer
sphere `Metric.sphere 0 R₂`. -/
theorem pmeInterface_of_pmePhase_eq_filledBall {d : ℕ} {R₂ : ℝ} (hR₂ : 0 < R₂)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : pmePhase Set.univ u = Metric.ball 0 R₂) :
    pmeInterface Set.univ u = Metric.sphere 0 R₂ := by
  rw [pmeInterface_def, hu, frontier_ball_eq_sphere 0 hR₂]

end InterfaceTopology

end

end Papers.arxiv_2501_03083
