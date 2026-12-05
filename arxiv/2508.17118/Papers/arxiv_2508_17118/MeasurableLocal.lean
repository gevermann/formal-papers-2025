

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Péter Tóth, "Measurable solutions of an
   alternative functional equation", arXiv:2508.17118 (v1), https://arxiv.org/abs/2508.17118v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_17118.Defs

import Mathlib.MeasureTheory.Measure.Haar.Basic

/-!
# Alternative Functional Equation: Local Measurable Properties

Local measure-theoretic and Steinhaus-constancy results for measurable solutions of
$$\varphi\!\left(\frac{x + y}{2}\right)(\psi_1(x) - \psi_2(y)) = 0 \qquad (x \in I_1,\, y \in I_2)$$
from Section 3 of Péter Tóth's paper *Measurable solutions of an alternative functional equation*
(`arXiv:2508.17118v1`).

## Main declarations

* `Papers.arxiv_2508_17118.prop_measure`: right-interval Lebesgue positivity at some point of
  every positive-measure null-measurable subset of `ℝ`.
* `Papers.arxiv_2508_17118.coro_positive_measure`: specialization to
  `suppOn φ (midpointSet I₁ I₂)` for open intervals `I₁, I₂` and a null-measurable function `φ`
  with positive support measure.
* `Papers.arxiv_2508_17118.lemm_locally_constant`: local constancy of `ψ₁` on `K` and `ψ₂` on
  `reflectSet K {s}` at the same constant value `l` whenever `K ⊆ I₁` is a nonempty interval with
  `reflectSet K {s} ⊆ I₂` and `s` satisfies right-interval support positivity.
* `Papers.arxiv_2508_17118.prop_end_constant`: endpoint constancy dichotomy (`PropEndCase1`,
  `PropEndCase2`, or `PropEndCase3`) for measurable solutions at a midpoint `s = (γ₁ + γ₂) / 2`
  with right-interval support positivity.
* `Papers.arxiv_2508_17118.prop_end_constant_exclusive`: sharp mutually exclusive endpoint
  dichotomy (`PropEndCase1Strict`, `PropEndCase2Strict`, or `PropEndCase3`).
* `Papers.arxiv_2508_17118.prop_end_constant_unique`: combined existence and pairwise mutual
  exclusivity of `PropEndCase1Strict`, `PropEndCase2Strict`, and `PropEndCase3`.
* `Papers.arxiv_2508_17118.propEndCase1Strict_disjoint_propEndCase2Strict`,
  `Papers.arxiv_2508_17118.propEndCase1Strict_disjoint_propEndCase3`,
  `Papers.arxiv_2508_17118.propEndCase2Strict_disjoint_propEndCase3`: pairwise disjointness of
  the three strict endpoint cases.

## Source correspondence

From `P-Toth_Measurable_solutions_of_an_alternative_func_eq.tex`:
* `\label{prop-measure}`: `Papers.arxiv_2508_17118.prop_measure`.
* `\label{coro-positive_measure}`: `Papers.arxiv_2508_17118.coro_positive_measure` (generalized by
  omitting unused `ψ₁, ψ₂` and the functional-equation hypothesis).
* `\label{lemm-locally_constant}`: `Papers.arxiv_2508_17118.lemm_locally_constant` (omitting
  redundant `s ∈ midpointSet I₁ I₂`, which follows from `K.Nonempty`, `K ⊆ I₁`, and
  `reflectSet K {s} ⊆ I₂`).
* `\label{prop_end_constant}`: `Papers.arxiv_2508_17118.prop_end_constant`,
  `Papers.arxiv_2508_17118.prop_end_constant_exclusive`,
  `Papers.arxiv_2508_17118.prop_end_constant_unique`,
  `Papers.arxiv_2508_17118.propEndCase1Strict_disjoint_propEndCase2Strict`,
  `Papers.arxiv_2508_17118.propEndCase1Strict_disjoint_propEndCase3`,
  `Papers.arxiv_2508_17118.propEndCase2Strict_disjoint_propEndCase3`.

## Formalization notes

In `\label{prop_end_constant}`, the claim that "exactly one" of the three unmodified cases holds
is not true verbatim because `PropEndCase1`, `PropEndCase2`, and `PropEndCase3` overlap (for
instance, when `φ ≡ 1` and `ψ₁ ≡ ψ₂ ≡ 0` on `ℝ` with `γ₁ = γ₂ = 0`, all three cases hold
simultaneously). `Papers.arxiv_2508_17118.prop_end_constant` proves the valid disjunction, while
`Papers.arxiv_2508_17118.prop_end_constant_exclusive`,
`Papers.arxiv_2508_17118.prop_end_constant_unique`, and the three `*_disjoint_*` theorems
establish existence and pairwise mutual exclusivity for the strict cases `PropEndCase1Strict`,
`PropEndCase2Strict`, and `PropEndCase3`.
-/

@[expose] public section

namespace Papers.arxiv_2508_17118

open Function MeasureTheory Real Set
open scoped Pointwise

/-! ### 1. Right-Interval Lebesgue Density Positivity -/

/-- For every Lebesgue null-measurable set `A : Set ℝ` of strictly positive Lebesgue measure, there
exists `s ∈ A` such that `0 < volume (A ∩ Set.Icc s (s + δ))` for every `δ > 0`. -/
theorem prop_measure {A : Set ℝ} (hA : NullMeasurableSet A volume) (hApos : 0 < volume A) :
    ∃ s ∈ A, ∀ δ : ℝ, 0 < δ → 0 < volume (A ∩ Set.Icc s (s + δ)) :=
  exists_mem_forall_volume_inter_Icc_pos hA hApos

/-- For nonempty open intervals `I₁, I₂ : Set ℝ` and a function `φ : ℝ → ℝ` that is
null-measurable with respect to `volume.restrict (midpointSet I₁ I₂)` with
`0 < volume (suppOn φ (midpointSet I₁ I₂))`, there exists `s ∈ suppOn φ (midpointSet I₁ I₂)` such
that `suppOn φ (midpointSet I₁ I₂) ∩ Set.Icc s (s + δ)` has positive measure for all `δ > 0`.

This cleanly generalizes the source corollary by dropping the unused functions `ψ₁, ψ₂` and the
functional-equation hypothesis. -/
theorem coro_positive_measure {I₁ I₂ : Set ℝ} (hI₁ : IsOpenInterval I₁) (hI₂ : IsOpenInterval I₂)
    {φ : ℝ → ℝ} (hφ : NullMeasurable φ (volume.restrict (midpointSet I₁ I₂)))
    (hpos : 0 < volume (suppOn φ (midpointSet I₁ I₂))) :
    ∃ s ∈ suppOn φ (midpointSet I₁ I₂),
      ∀ δ : ℝ, 0 < δ → 0 < volume (suppOn φ (midpointSet I₁ I₂) ∩ Set.Icc s (s + δ)) :=
  prop_measure (nullMeasurableSet_suppOn hφ (hI₁.midpointSet hI₂).isOpen.measurableSet) hpos

/-! ### 2. Local Constancy via Steinhaus's Theorem -/

private lemma eq_of_midpoint_mem_suppOn {I₁ I₂ : Set ℝ} {φ ψ₁ ψ₂ : ℝ → ℝ}
    (hsol : IsAltFuncEqSolution I₁ I₂ φ ψ₁ ψ₂) {x y : ℝ} (hx : x ∈ I₁) (hy : y ∈ I₂)
    (hm : (x + y) / 2 ∈ suppOn φ (midpointSet I₁ I₂)) : ψ₁ x = ψ₂ y := by
  have heq : φ ((x + y) / 2) * (ψ₁ x - ψ₂ y) = 0 := (isAltFuncEqSolution_iff.mp hsol) x hx y hy
  have hne : φ ((x + y) / 2) ≠ 0 := (mem_suppOn.mp hm).2
  exact sub_eq_zero.mp ((mul_eq_zero.mp heq).resolve_left hne)

private lemma exists_pos_ball_subset_sub_suppOn_inter_Icc {I₁ I₂ : Set ℝ}
    (hI₁ : IsOpenInterval I₁) (hI₂ : IsOpenInterval I₂) {φ : ℝ → ℝ}
    (hφ : NullMeasurable φ (volume.restrict (midpointSet I₁ I₂))) {s : ℝ}
    (hs : ∀ δ : ℝ, 0 < δ → 0 < volume (suppOn φ (midpointSet I₁ I₂) ∩ Set.Icc s (s + δ)))
    {d : ℝ} (hd : 0 < d) :
    ∃ ε : ℝ, 0 < ε ∧ Metric.ball (0 : ℝ) ε ⊆
      (suppOn φ (midpointSet I₁ I₂) ∩ Set.Icc s (s + d)) -
        (suppOn φ (midpointSet I₁ I₂) ∩ Set.Icc s (s + d)) := by
  let E : Set ℝ := suppOn φ (midpointSet I₁ I₂) ∩ Set.Icc s (s + d)
  have hE_null : NullMeasurableSet E volume :=
    (nullMeasurableSet_suppOn hφ (hI₁.midpointSet hI₂).isOpen.measurableSet).inter
      measurableSet_Icc.nullMeasurableSet
  have hE_pos : 0 < volume E := hs d hd
  have hE_ne_top : volume E ≠ ⊤ := by
    have hle : volume E ≤ volume (Set.Icc s (s + d)) := measure_mono Set.inter_subset_right
    have hlt : volume (Set.Icc s (s + d)) < ⊤ := by
      rw [Real.volume_Icc]
      exact ENNReal.ofReal_lt_top
    exact (hle.trans_lt hlt).ne
  obtain ⟨E₀, hE₀_sub, hE₀_meas, hE₀_ae⟩ := hE_null.exists_measurable_subset_ae_eq
  have hE₀_pos : 0 < volume E₀ := by rwa [measure_congr hE₀_ae]
  have hE₀_ne_top : volume E₀ ≠ ⊤ := by rwa [measure_congr hE₀_ae]
  have hnhds : E₀ - E₀ ∈ nhds (0 : ℝ) :=
    Measure.sub_mem_nhds_zero_of_addHaar_pos_ne_top volume E₀ hE₀_meas hE₀_pos hE₀_ne_top
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  exact ⟨ε, hε, hball.trans (Set.sub_subset_sub hE₀_sub hE₀_sub)⟩

private lemma locally_constant_reflect_eq {I₁ I₂ : Set ℝ} (hI₁ : IsOpenInterval I₁)
    (hI₂ : IsOpenInterval I₂) {φ ψ₁ ψ₂ : ℝ → ℝ} (hsol : IsAltFuncEqSolution I₁ I₂ φ ψ₁ ψ₂)
    (hφ : NullMeasurable φ (volume.restrict (midpointSet I₁ I₂))) {s : ℝ}
    (hs : ∀ δ : ℝ, 0 < δ → 0 < volume (suppOn φ (midpointSet I₁ I₂) ∩ Set.Icc s (s + δ)))
    {K : Set ℝ} (hKI₁ : K ⊆ I₁) (hKrefl : reflectSet K {s} ⊆ I₂)
    {x₀ : ℝ} (hx₀ : x₀ ∈ K) : ψ₁ x₀ = ψ₂ (2 * s - x₀) := by
  have hx₀I₁ : x₀ ∈ I₁ := hKI₁ hx₀
  have hy₀_refl : 2 * s - x₀ ∈ reflectSet K {s} := by
    rw [mem_reflectSet_singleton_iff, sub_sub_cancel]
    exact hx₀
  have hy₀I₂ : 2 * s - x₀ ∈ I₂ := hKrefl hy₀_refl
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.isOpen_iff.mp hI₁.isOpen x₀ hx₀I₁
  obtain ⟨r₂, hr₂, hball₂⟩ := Metric.isOpen_iff.mp hI₂.isOpen (2 * s - x₀) hy₀I₂
  let d : ℝ := min r₁ r₂ / 3
  have hd : 0 < d := by positivity
  obtain ⟨ε, hε, hball_sub⟩ := exists_pos_ball_subset_sub_suppOn_inter_Icc hI₁ hI₂ hφ hs hd
  let δ : ℝ := min (d / 2) (ε / 2)
  have hδ : 0 < δ := lt_min (half_pos hd) (half_pos hε)
  have hδ_ne : volume (suppOn φ (midpointSet I₁ I₂) ∩ Set.Icc s (s + δ)) ≠ 0 := (hs δ hδ).ne'
  obtain ⟨s₃, hs₃A, hs₃_ge, hs₃_le⟩ := nonempty_of_measure_ne_zero hδ_ne
  have hs₃_ball : s₃ - s ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hs₃_ge)]
    linarith [min_le_right (d / 2) (ε / 2)]
  obtain ⟨s₂, hs₂, s₁, hs₁, hs_eq⟩ := hball_sub hs₃_ball
  let y₁ : ℝ := 2 * s₁ - x₀
  let x₁ : ℝ := 2 * s₂ - y₁
  have hy₁I₂ : y₁ ∈ I₂ := by
    refine hball₂ ?_
    rw [Metric.mem_ball, Real.dist_eq]
    have hdiff : y₁ - (2 * s - x₀) = 2 * (s₁ - s) := by dsimp [y₁]; ring
    rw [hdiff, abs_of_nonneg (by linarith [hs₁.2.1])]
    have hdr₂ : d ≤ r₂ / 3 := div_le_div_of_nonneg_right (min_le_right r₁ r₂) (by norm_num)
    linarith [hs₁.2.2]
  have hx₁I₁ : x₁ ∈ I₁ := by
    refine hball₁ ?_
    rw [Metric.mem_ball, Real.dist_eq]
    have hdiff : x₁ - x₀ = 2 * (s₃ - s) := by dsimp [x₁, y₁]; linarith [hs_eq]
    rw [hdiff, abs_of_nonneg (by linarith)]
    have hdr₁ : d ≤ r₁ / 3 := div_le_div_of_nonneg_right (min_le_left r₁ r₂) (by norm_num)
    linarith [min_le_left (d / 2) (ε / 2)]
  have hm₁ : (x₀ + y₁) / 2 ∈ suppOn φ (midpointSet I₁ I₂) := by
    have heq : (x₀ + y₁) / 2 = s₁ := by dsimp [y₁]; ring
    simpa only [heq] using hs₁.1
  have hm₂ : (x₁ + y₁) / 2 ∈ suppOn φ (midpointSet I₁ I₂) := by
    have heq : (x₁ + y₁) / 2 = s₂ := by dsimp [x₁]; ring
    simpa only [heq] using hs₂.1
  have hm₃ : (x₁ + (2 * s - x₀)) / 2 ∈ suppOn φ (midpointSet I₁ I₂) := by
    have heq : (x₁ + (2 * s - x₀)) / 2 = s₃ := by dsimp [x₁, y₁]; linarith [hs_eq]
    simpa only [heq] using hs₃A
  have h1 : ψ₁ x₀ = ψ₂ y₁ := eq_of_midpoint_mem_suppOn hsol hx₀I₁ hy₁I₂ hm₁
  have h2 : ψ₁ x₁ = ψ₂ y₁ := eq_of_midpoint_mem_suppOn hsol hx₁I₁ hy₁I₂ hm₂
  have h3 : ψ₁ x₁ = ψ₂ (2 * s - x₀) := eq_of_midpoint_mem_suppOn hsol hx₁I₁ hy₀I₂ hm₃
  exact h1.trans (h2.symm.trans h3)

private lemma locally_constant_lt_eq {I₁ I₂ : Set ℝ} (hI₁ : IsOpenInterval I₁)
    (hI₂ : IsOpenInterval I₂) {φ ψ₁ ψ₂ : ℝ → ℝ} (hsol : IsAltFuncEqSolution I₁ I₂ φ ψ₁ ψ₂)
    (hφ : NullMeasurable φ (volume.restrict (midpointSet I₁ I₂))) {s : ℝ}
    (hs : ∀ δ : ℝ, 0 < δ → 0 < volume (suppOn φ (midpointSet I₁ I₂) ∩ Set.Icc s (s + δ)))
    {K : Set ℝ} (hK_ord : K.OrdConnected) (hKI₁ : K ⊆ I₁) (hKrefl : reflectSet K {s} ⊆ I₂)
    {x y : ℝ} (hx : x ∈ K) (hy : y ∈ K) (hxy : x < y) : ψ₁ x = ψ₁ y := by
  have hy_refl : 2 * s - y ∈ I₂ :=
    hKrefl (mem_reflectSet_singleton_iff.mpr (by rw [sub_sub_cancel]; exact hy))
  have hx_refl : 2 * s - x ∈ I₂ :=
    hKrefl (mem_reflectSet_singleton_iff.mpr (by rw [sub_sub_cancel]; exact hx))
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hI₂.isOpen (2 * s - x) hx_refl
  let d : ℝ := r / 3
  have hd : 0 < d := by positivity
  have htop_mem : 2 * s - x + 2 * d ∈ I₂ := by
    refine hball ?_
    rw [Metric.mem_ball, Real.dist_eq]
    have hdiff : 2 * s - x + 2 * d - (2 * s - x) = 2 * d := by ring
    rw [hdiff, abs_of_pos (by positivity)]
    dsimp [d]; linarith
  have hI₂_sub : Set.Icc (2 * s - y) (2 * s - x + 2 * d) ⊆ I₂ :=
    hI₂.ordConnected.out hy_refl htop_mem
  obtain ⟨ε, hε, hball_sub⟩ := exists_pos_ball_subset_sub_suppOn_inter_Icc hI₁ hI₂ hφ hs hd
  obtain ⟨m, hm_gt⟩ := exists_nat_gt ((y - x) / (2 * ε))
  have hm_pos_real : (0 : ℝ) < (m : ℝ) := lt_trans (div_pos (sub_pos.mpr hxy) (by positivity)) hm_gt
  have hm_ne : (m : ℝ) ≠ 0 := hm_pos_real.ne'
  let h : ℝ := (y - x) / (2 * (m : ℝ))
  have hh_pos : 0 < h := by dsimp [h]; positivity
  have hh_lt : h < ε := by
    dsimp [h]
    rw [div_lt_iff₀ (by positivity)] at hm_gt ⊢
    linarith
  have hh_ball : h ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos hh_pos]
    exact hh_lt
  obtain ⟨s₂, hs₂, s₁, hs₁, hs_eq⟩ := hball_sub hh_ball
  let step : ℕ → ℝ := fun j ↦ x + (j : ℝ) * (2 * h)
  have hstep_mem : ∀ j : ℕ, j ≤ m → step j ∈ I₁ := by
    intro j hj
    have hjm : (j : ℝ) ≤ (m : ℝ) := by exact_mod_cast hj
    have hlo : x ≤ step j := by dsimp [step]; nlinarith [hh_pos]
    have hhi : step j ≤ y := by
      dsimp [step, h]
      have hm2 : (m : ℝ) * (2 * ((y - x) / (2 * (m : ℝ)))) = y - x := by field_simp
      nlinarith [hh_pos]
    exact hKI₁ (hK_ord.out hx hy ⟨hlo, hhi⟩)
  have hstep_eq : ∀ j : ℕ, j ≤ m → ψ₁ (step j) = ψ₁ x := by
    intro j hj
    induction j with
    | zero => simp [step]
    | succ j ih =>
      have hj_le : j ≤ m := Nat.le_of_succ_le hj
      have hj_real : (j : ℝ) ≤ (m : ℝ) := by exact_mod_cast hj_le
      have hx_ge : x ≤ step j := by dsimp [step]; nlinarith [hh_pos]
      have hx_le : step j ≤ y := by
        dsimp [step, h]
        have hm2 : (m : ℝ) * (2 * ((y - x) / (2 * (m : ℝ)))) = y - x := by field_simp
        nlinarith [hh_pos]
      let yj : ℝ := 2 * s₁ - step j
      have hyjI₂ : yj ∈ I₂ := by
        refine hI₂_sub ⟨?_, ?_⟩
        · dsimp [yj]; linarith [hs₁.2.1]
        · dsimp [yj]; linarith [hs₁.2.2]
      have hm₁ : (step j + yj) / 2 ∈ suppOn φ (midpointSet I₁ I₂) := by
        have heq : (step j + yj) / 2 = s₁ := by dsimp [yj]; ring
        simpa only [heq] using hs₁.1
      have hm₂ : (step (j + 1) + yj) / 2 ∈ suppOn φ (midpointSet I₁ I₂) := by
        have heq : (step (j + 1) + yj) / 2 = s₂ := by
          dsimp [step, yj]
          push_cast
          linarith [hs_eq]
        simpa only [heq] using hs₂.1
      have h1 : ψ₁ (step j) = ψ₂ yj := eq_of_midpoint_mem_suppOn hsol (hstep_mem j hj_le) hyjI₂ hm₁
      have h2 : ψ₁ (step (j + 1)) = ψ₂ yj :=
        eq_of_midpoint_mem_suppOn hsol (hstep_mem (j + 1) hj) hyjI₂ hm₂
      exact (h2.trans h1.symm).trans (ih hj_le)
  have hstep_m : step m = y := by
    dsimp [step, h]
    field_simp
    ring
  exact (hstep_m ▸ hstep_eq m le_rfl).symm

/-- **Local constancy on reflected intervals**: if `(φ, ψ₁, ψ₂)` solves the alternative functional
equation on `I₁ × I₂`, `φ` is `volume.restrict (midpointSet I₁ I₂)`-null-measurable, `s : ℝ`
satisfies `0 < volume (suppOn φ (midpointSet I₁ I₂) ∩ Set.Icc s (s + δ))` for every `δ > 0`, and
`K ⊆ I₁` is a nonempty interval with `reflectSet K {s} ⊆ I₂`, then `ψ₁` on `K` and `ψ₂` on
`reflectSet K {s}` are equal to a common constant `l : ℝ`.

This omits the redundant hypothesis `s ∈ midpointSet I₁ I₂`, which follows automatically from
`hK_ne`, `hKI₁`, and `hKrefl`. -/
theorem lemm_locally_constant {I₁ I₂ : Set ℝ} (hI₁ : IsOpenInterval I₁) (hI₂ : IsOpenInterval I₂)
    {φ ψ₁ ψ₂ : ℝ → ℝ} (hsol : IsAltFuncEqSolution I₁ I₂ φ ψ₁ ψ₂)
    (hφ : NullMeasurable φ (volume.restrict (midpointSet I₁ I₂))) {s : ℝ}
    (hs : ∀ δ : ℝ, 0 < δ → 0 < volume (suppOn φ (midpointSet I₁ I₂) ∩ Set.Icc s (s + δ)))
    {K : Set ℝ} (hK_ne : K.Nonempty) (hK_ord : K.OrdConnected) (hKI₁ : K ⊆ I₁)
    (hKrefl : reflectSet K {s} ⊆ I₂) :
    ∃ l : ℝ, (∀ x ∈ K, ψ₁ x = l) ∧ (∀ y ∈ reflectSet K {s}, ψ₂ y = l) := by
  obtain ⟨x₀, hx₀⟩ := hK_ne
  refine ⟨ψ₁ x₀, fun x hx ↦ ?_, fun y hy ↦ ?_⟩
  · rcases lt_trichotomy x x₀ with hlt | rfl | hgt
    · exact locally_constant_lt_eq hI₁ hI₂ hsol hφ hs hK_ord hKI₁ hKrefl hx hx₀ hlt
    · rfl
    · exact (locally_constant_lt_eq hI₁ hI₂ hsol hφ hs hK_ord hKI₁ hKrefl hx₀ hx hgt).symm
  · have hzK : 2 * s - y ∈ K := mem_reflectSet_singleton_iff.mp hy
    have hψ₁z : ψ₁ (2 * s - y) = ψ₁ x₀ := by
      rcases lt_trichotomy (2 * s - y) x₀ with hlt | heq | hgt
      · exact locally_constant_lt_eq hI₁ hI₂ hsol hφ hs hK_ord hKI₁ hKrefl hzK hx₀ hlt
      · rw [heq]
      · exact (locally_constant_lt_eq hI₁ hI₂ hsol hφ hs hK_ord hKI₁ hKrefl hx₀ hzK hgt).symm
    have hrefl : ψ₁ (2 * s - y) = ψ₂ (2 * s - (2 * s - y)) :=
      locally_constant_reflect_eq hI₁ hI₂ hsol hφ hs hKI₁ hKrefl hzK
    rw [sub_sub_cancel] at hrefl
    exact hrefl.symm.trans hψ₁z

/-! ### 3. Endpoint Constancy Dichotomy and Strict Mutual Exclusivity -/

private lemma eInf_le_eInf_of_subset {S T : Set ℝ} (hST : S ⊆ T) : eInf T ≤ eInf S := by
  rw [eInf_def, eInf_def]
  exact sInf_le_sInf (Set.image_mono hST)

private lemma eSup_le_eSup_of_subset {S T : Set ℝ} (hST : S ⊆ T) : eSup S ≤ eSup T := by
  rw [eSup_def, eSup_def]
  exact sSup_le_sSup (Set.image_mono hST)

private lemma reflectSet_inter_reflectSet (I₁ I₂ : Set ℝ) (s : ℝ) :
    reflectSet (I₁ ∩ reflectSet I₂ {s}) {s} = I₂ ∩ reflectSet I₁ {s} := by
  ext y
  simp only [mem_reflectSet_singleton_iff, Set.mem_inter_iff, sub_sub_cancel, and_comm]

private lemma not_eInf_lt_and_reflect_eSup_lt {I₁ I₂ : Set ℝ} (hI₁ : IsOpenInterval I₁)
    (hI₂ : IsOpenInterval I₂) (s : ℝ) {γ₁ : ℝ} (hγ₁ : γ₁ ∈ I₁ ∩ reflectSet I₂ {s}) :
    ¬ (eInf I₁ < eInf (I₁ ∩ reflectSet I₂ {s}) ∧
        eSup (I₂ ∩ reflectSet I₁ {s}) < eSup I₂) := by
  rintro ⟨hinf, hsup⟩
  let C₁ : Set ℝ := I₁ ∩ reflectSet I₂ {s}
  let C₂ : Set ℝ := I₂ ∩ reflectSet I₁ {s}
  have hC₁ : IsOpenInterval C₁ := hI₁.inter (hI₂.reflectSet_singleton s) ⟨γ₁, hγ₁⟩
  have hC₁_refl : reflectSet C₁ {s} = C₂ := reflectSet_inter_reflectSet I₁ I₂ s
  have hC₂ : IsOpenInterval C₂ := hC₁_refl ▸ hC₁.reflectSet_singleton s
  have hne_bot : eInf C₁ ≠ ⊥ := (bot_le.trans_lt hinf).ne'
  have hne_top : eInf C₁ ≠ ⊤ := ((eInf_le_coe hγ₁).trans_lt (EReal.coe_lt_top γ₁)).ne
  let a₁ : ℝ := (eInf C₁).toReal
  have ha₁ : (a₁ : EReal) = eInf C₁ := EReal.coe_toReal hne_top hne_bot
  have heSupC₂ : eSup C₂ = ((2 * s - a₁ : ℝ) : EReal) := by
    rw [← hC₁_refl, eSup_reflectSet_singleton, ← ha₁, ← EReal.coe_sub]
  have ha₁I₁ : a₁ ∈ I₁ := by
    rw [hI₁.eq_eIoo, mem_eIoo, ha₁]
    exact ⟨hinf, hC₁.eInf_lt_eSup.trans_le (eSup_le_eSup_of_subset Set.inter_subset_left)⟩
  have ha₁I₂ : 2 * s - a₁ ∈ I₂ := by
    rw [hI₂.eq_eIoo, mem_eIoo, ← heSupC₂]
    exact ⟨(eInf_le_eInf_of_subset Set.inter_subset_left).trans_lt hC₂.eInf_lt_eSup, hsup⟩
  have ha₁C₁ : a₁ ∈ C₁ := ⟨ha₁I₁, mem_reflectSet_singleton_iff.mpr ha₁I₂⟩
  exact (lt_irrefl (eInf C₁)) (ha₁ ▸ eInf_lt_coe_of_mem_isOpen hC₁.isOpen ha₁C₁)

/-- `PropEndCase1Strict` and `PropEndCase3` are mutually exclusive. -/
theorem propEndCase1Strict_disjoint_propEndCase3 {I₁ I₂ : Set ℝ} {ψ₁ ψ₂ : ℝ → ℝ} {γ₁ γ₂ : ℝ}
    (h1 : PropEndCase1Strict I₁ I₂ ψ₁ ψ₂ γ₁ γ₂) : ¬ PropEndCase3 I₁ I₂ ψ₁ ψ₂ := by
  have hnc := (propEndCase1Strict_iff.mp h1).2
  intro h3
  rcases propEndCase3_iff.mp h3 with hψ₁ | hψ₂
  · exact hnc.1 hψ₁
  · exact hnc.2 hψ₂

/-- `PropEndCase2Strict` and `PropEndCase3` are mutually exclusive. -/
theorem propEndCase2Strict_disjoint_propEndCase3 {I₁ I₂ : Set ℝ} {ψ₁ ψ₂ : ℝ → ℝ} {γ₁ γ₂ : ℝ}
    (h2 : PropEndCase2Strict I₁ I₂ ψ₁ ψ₂ γ₁ γ₂) : ¬ PropEndCase3 I₁ I₂ ψ₁ ψ₂ := by
  have hnc := (propEndCase2Strict_iff.mp h2).2
  intro h3
  rcases propEndCase3_iff.mp h3 with hψ₁ | hψ₂
  · exact hnc.1 hψ₁
  · exact hnc.2 hψ₂

/-- On an open interval `I₁`, `PropEndCase1Strict` and `PropEndCase2Strict` are mutually exclusive:
overlap at `γ₁ ∈ P₁ ∩ Q₁` yields `P₁ ∪ Q₁ = I₁` and forces `ψ₁` to be constant on `I₁`. -/
theorem propEndCase1Strict_disjoint_propEndCase2Strict {I₁ I₂ : Set ℝ} (hI₁ : IsOpenInterval I₁)
    {ψ₁ ψ₂ : ℝ → ℝ} {γ₁ γ₂ : ℝ} (h1 : PropEndCase1Strict I₁ I₂ ψ₁ ψ₂ γ₁ γ₂) :
    ¬ PropEndCase2Strict I₁ I₂ ψ₁ ψ₂ γ₁ γ₂ := by
  intro h2
  rcases propEndCase1Strict_iff.mp h1 with ⟨hc1, hnc₁, _⟩
  rcases propEndCase2Strict_iff.mp h2 with ⟨hc2, _, _⟩
  rcases propEndCase1_iff.mp hc1 with
    ⟨l₁, P₁, _, hP₁, _, hγ₁P₁, heInfP₁, _, _, _, _, hψ₁P₁, _⟩
  rcases propEndCase2_iff.mp hc2 with
    ⟨l₂, Q₁, _, hQ₁, _, hγ₁Q₁, heSupQ₁, _, _, _, _, hψ₁Q₁, _⟩
  have hl : l₁ = l₂ := (hψ₁P₁ γ₁ hγ₁P₁).symm.trans (hψ₁Q₁ γ₁ hγ₁Q₁)
  apply hnc₁
  refine constOn_iff.mpr ⟨l₁, fun x hx ↦ ?_⟩
  rcases le_total x γ₁ with hxγ₁ | hγ₁x
  · have hinf : eInf P₁ < (x : EReal) := heInfP₁.symm ▸ eInf_lt_coe_of_mem_isOpen hI₁.isOpen hx
    have hsup : (x : EReal) < eSup P₁ :=
      (EReal.coe_le_coe_iff.mpr hxγ₁).trans_lt (coe_lt_eSup_of_mem_isOpen hP₁.isOpen hγ₁P₁)
    have hxP₁ : x ∈ P₁ := hP₁.eq_eIoo ▸ mem_eIoo.mpr ⟨hinf, hsup⟩
    exact hψ₁P₁ x hxP₁
  · have hsup : (x : EReal) < eSup Q₁ := heSupQ₁.symm ▸ coe_lt_eSup_of_mem_isOpen hI₁.isOpen hx
    have hinf : eInf Q₁ < (x : EReal) :=
      (eInf_lt_coe_of_mem_isOpen hQ₁.isOpen hγ₁Q₁).trans_le (EReal.coe_le_coe_iff.mpr hγ₁x)
    have hxQ₁ : x ∈ Q₁ := hQ₁.eq_eIoo ▸ mem_eIoo.mpr ⟨hinf, hsup⟩
    exact (hψ₁Q₁ x hxQ₁).trans hl.symm

/-- **Exclusive endpoint constancy dichotomy**: under the hypotheses of `prop_end_constant`, at
least one of the pairwise mutually exclusive strict cases `PropEndCase1Strict`,
`PropEndCase2Strict`, or `PropEndCase3` holds. -/
theorem prop_end_constant_exclusive {I₁ I₂ : Set ℝ} (hI₁ : IsOpenInterval I₁)
    (hI₂ : IsOpenInterval I₂) {φ ψ₁ ψ₂ : ℝ → ℝ} (hsol : IsAltFuncEqSolution I₁ I₂ φ ψ₁ ψ₂)
    (hφ : NullMeasurable φ (volume.restrict (midpointSet I₁ I₂)))
    {γ₁ γ₂ : ℝ} (hγ₁ : γ₁ ∈ I₁) (hγ₂ : γ₂ ∈ I₂)
    (hs : ∀ δ : ℝ, 0 < δ →
      0 < volume (suppOn φ (midpointSet I₁ I₂) ∩
        Set.Icc ((γ₁ + γ₂) / 2) ((γ₁ + γ₂) / 2 + δ))) :
    PropEndCase1Strict I₁ I₂ ψ₁ ψ₂ γ₁ γ₂ ∨ PropEndCase2Strict I₁ I₂ ψ₁ ψ₂ γ₁ γ₂ ∨
      PropEndCase3 I₁ I₂ ψ₁ ψ₂ := by
  by_cases h3 : PropEndCase3 I₁ I₂ ψ₁ ψ₂
  · exact Or.inr (Or.inr h3)
  rw [propEndCase3_iff, not_or] at h3
  obtain ⟨hnc₁, hnc₂⟩ := h3
  let s : ℝ := (γ₁ + γ₂) / 2
  let C₁ : Set ℝ := I₁ ∩ reflectSet I₂ {s}
  let C₂ : Set ℝ := I₂ ∩ reflectSet I₁ {s}
  have hγ₁C₁ : γ₁ ∈ C₁ := by
    refine ⟨hγ₁, mem_reflectSet_singleton_iff.mpr ?_⟩
    have heq : 2 * s - γ₁ = γ₂ := by dsimp [s]; ring
    rw [heq]
    exact hγ₂
  have hγ₂C₂ : γ₂ ∈ C₂ := by
    refine ⟨hγ₂, mem_reflectSet_singleton_iff.mpr ?_⟩
    have heq : 2 * s - γ₂ = γ₁ := by dsimp [s]; ring
    rw [heq]
    exact hγ₁
  have hC₁ : IsOpenInterval C₁ := hI₁.inter (hI₂.reflectSet_singleton s) ⟨γ₁, hγ₁C₁⟩
  have hC₁_refl : reflectSet C₁ {s} = C₂ := reflectSet_inter_reflectSet I₁ I₂ s
  have hC₂ : IsOpenInterval C₂ := hC₁_refl ▸ hC₁.reflectSet_singleton s
  obtain ⟨l, hψ₁C₁, hψ₂_refl⟩ :=
    lemm_locally_constant hI₁ hI₂ hsol hφ hs ⟨γ₁, hγ₁C₁⟩ hC₁.ordConnected Set.inter_subset_left
      (hC₁_refl ▸ Set.inter_subset_left)
  have hψ₂C₂ : ∀ y ∈ C₂, ψ₂ y = l := fun y hy ↦ hψ₂_refl y (hC₁_refl.symm ▸ hy)
  have hC₁_ne : C₁ ≠ I₁ := fun heq ↦ hnc₁ (constOn_iff.mpr ⟨l, heq ▸ hψ₁C₁⟩)
  have hC₂_ne : C₂ ≠ I₂ := fun heq ↦ hnc₂ (constOn_iff.mpr ⟨l, heq ▸ hψ₂C₂⟩)
  have hC₁_ssub : C₁ ⊂ I₁ := Set.ssubset_iff_subset_ne.mpr ⟨Set.inter_subset_left, hC₁_ne⟩
  have hC₂_ssub : C₂ ⊂ I₂ := Set.ssubset_iff_subset_ne.mpr ⟨Set.inter_subset_left, hC₂_ne⟩
  have hnot_both₁ : ¬ (eInf C₁ = eInf I₁ ∧ eSup C₁ = eSup I₁) := by
    rintro ⟨hi, hs'⟩
    apply hC₁_ne
    rw [hC₁.eq_eIoo, hI₁.eq_eIoo, hi, hs']
  have hnot_both₂ : ¬ (eInf C₂ = eInf I₂ ∧ eSup C₂ = eSup I₂) := by
    rintro ⟨hi, hs'⟩
    apply hC₂_ne
    rw [hC₂.eq_eIoo, hI₂.eq_eIoo, hi, hs']
  have hinf₁_le : eInf I₁ ≤ eInf C₁ := eInf_le_eInf_of_subset Set.inter_subset_left
  have hsup₁_le : eSup C₁ ≤ eSup I₁ := eSup_le_eSup_of_subset Set.inter_subset_left
  have hinf₂_le : eInf I₂ ≤ eInf C₂ := eInf_le_eInf_of_subset Set.inter_subset_left
  have hsup₂_le : eSup C₂ ≤ eSup I₂ := eSup_le_eSup_of_subset Set.inter_subset_left
  rcases hinf₁_le.lt_or_eq with hinf₁_lt | hinf₁_eq
  · have hsup₂_eq : eSup C₂ = eSup I₂ := by
      by_contra hne
      exact not_eInf_lt_and_reflect_eSup_lt hI₁ hI₂ s hγ₁C₁ ⟨hinf₁_lt, hsup₂_le.lt_of_ne hne⟩
    have hinf₂_lt : eInf I₂ < eInf C₂ :=
      hinf₂_le.lt_of_ne (fun heq ↦ hnot_both₂ ⟨heq.symm, hsup₂_eq⟩)
    have hsup₁_eq : eSup C₁ = eSup I₁ := by
      by_contra hne
      exact not_eInf_lt_and_reflect_eSup_lt hI₂ hI₁ s hγ₂C₂ ⟨hinf₂_lt, hsup₁_le.lt_of_ne hne⟩
    exact Or.inr (Or.inl (propEndCase2Strict_iff.mpr
      ⟨propEndCase2_iff.mpr ⟨l, C₁, C₂, hC₁, hC₁_ssub, hγ₁C₁, hsup₁_eq, hC₂, hC₂_ssub, hγ₂C₂,
        hsup₂_eq, hψ₁C₁, hψ₂C₂⟩, hnc₁, hnc₂⟩))
  · have hsup₁_lt : eSup C₁ < eSup I₁ :=
      hsup₁_le.lt_of_ne (fun heq ↦ hnot_both₁ ⟨hinf₁_eq.symm, heq⟩)
    have hinf₂_eq : eInf C₂ = eInf I₂ := by
      by_contra hne
      exact (not_eInf_lt_and_reflect_eSup_lt hI₂ hI₁ s hγ₂C₂)
        ⟨hinf₂_le.lt_of_ne (Ne.symm hne), hsup₁_lt⟩
    exact Or.inl (propEndCase1Strict_iff.mpr
      ⟨propEndCase1_iff.mpr ⟨l, C₁, C₂, hC₁, hC₁_ssub, hγ₁C₁, hinf₁_eq.symm, hC₂, hC₂_ssub, hγ₂C₂,
        hinf₂_eq, hψ₁C₁, hψ₂C₂⟩, hnc₁, hnc₂⟩)

/-- **Endpoint constancy dichotomy**: if `(φ, ψ₁, ψ₂)` solves the alternative functional equation on
open intervals `I₁ × I₂`, `φ` is `volume.restrict (midpointSet I₁ I₂)`-null-measurable, and
`γ₁ ∈ I₁`, `γ₂ ∈ I₂` satisfy right-interval support positivity at `s = (γ₁ + γ₂) / 2`, then at
least one of `PropEndCase1`, `PropEndCase2`, or `PropEndCase3` holds. -/
theorem prop_end_constant {I₁ I₂ : Set ℝ} (hI₁ : IsOpenInterval I₁) (hI₂ : IsOpenInterval I₂)
    {φ ψ₁ ψ₂ : ℝ → ℝ} (hsol : IsAltFuncEqSolution I₁ I₂ φ ψ₁ ψ₂)
    (hφ : NullMeasurable φ (volume.restrict (midpointSet I₁ I₂)))
    {γ₁ γ₂ : ℝ} (hγ₁ : γ₁ ∈ I₁) (hγ₂ : γ₂ ∈ I₂)
    (hs : ∀ δ : ℝ, 0 < δ →
      0 < volume (suppOn φ (midpointSet I₁ I₂) ∩
        Set.Icc ((γ₁ + γ₂) / 2) ((γ₁ + γ₂) / 2 + δ))) :
    PropEndCase1 I₁ I₂ ψ₁ ψ₂ γ₁ γ₂ ∨ PropEndCase2 I₁ I₂ ψ₁ ψ₂ γ₁ γ₂ ∨
      PropEndCase3 I₁ I₂ ψ₁ ψ₂ := by
  rcases prop_end_constant_exclusive hI₁ hI₂ hsol hφ hγ₁ hγ₂ hs with h1 | h2 | h3
  · exact Or.inl (propEndCase1Strict_iff.mp h1).1
  · exact Or.inr (Or.inl (propEndCase2Strict_iff.mp h2).1)
  · exact Or.inr (Or.inr h3)

/-- **Unique endpoint constancy dichotomy**: under the hypotheses of `prop_end_constant`, at least
one of `PropEndCase1Strict`, `PropEndCase2Strict`, or `PropEndCase3` holds, and the three cases
are pairwise mutually exclusive. -/
theorem prop_end_constant_unique {I₁ I₂ : Set ℝ} (hI₁ : IsOpenInterval I₁)
    (hI₂ : IsOpenInterval I₂) {φ ψ₁ ψ₂ : ℝ → ℝ} (hsol : IsAltFuncEqSolution I₁ I₂ φ ψ₁ ψ₂)
    (hφ : NullMeasurable φ (volume.restrict (midpointSet I₁ I₂)))
    {γ₁ γ₂ : ℝ} (hγ₁ : γ₁ ∈ I₁) (hγ₂ : γ₂ ∈ I₂)
    (hs : ∀ δ : ℝ, 0 < δ →
      0 < volume (suppOn φ (midpointSet I₁ I₂) ∩
        Set.Icc ((γ₁ + γ₂) / 2) ((γ₁ + γ₂) / 2 + δ))) :
    (PropEndCase1Strict I₁ I₂ ψ₁ ψ₂ γ₁ γ₂ ∨ PropEndCase2Strict I₁ I₂ ψ₁ ψ₂ γ₁ γ₂ ∨
      PropEndCase3 I₁ I₂ ψ₁ ψ₂) ∧
    ¬ (PropEndCase1Strict I₁ I₂ ψ₁ ψ₂ γ₁ γ₂ ∧ PropEndCase2Strict I₁ I₂ ψ₁ ψ₂ γ₁ γ₂) ∧
    ¬ (PropEndCase1Strict I₁ I₂ ψ₁ ψ₂ γ₁ γ₂ ∧ PropEndCase3 I₁ I₂ ψ₁ ψ₂) ∧
    ¬ (PropEndCase2Strict I₁ I₂ ψ₁ ψ₂ γ₁ γ₂ ∧ PropEndCase3 I₁ I₂ ψ₁ ψ₂) :=
  ⟨prop_end_constant_exclusive hI₁ hI₂ hsol hφ hγ₁ hγ₂ hs,
    fun ⟨h1, h2⟩ ↦ propEndCase1Strict_disjoint_propEndCase2Strict hI₁ h1 h2,
    fun ⟨h1, h3⟩ ↦ propEndCase1Strict_disjoint_propEndCase3 h1 h3,
    fun ⟨h2, h3⟩ ↦ propEndCase2Strict_disjoint_propEndCase3 h2 h3⟩

end Papers.arxiv_2508_17118
