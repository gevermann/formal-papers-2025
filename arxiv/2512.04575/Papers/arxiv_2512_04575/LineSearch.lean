/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ting Li, Deren Han, Tanxing Wang, Xingju
   Cai, "Research on the descent direction of prediction correction algorithms for
   pseudo-convex/convex optimization problems", arXiv:2512.04575,
   https://arxiv.org/abs/2512.04575. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Basic

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Adaptive Backtracking Line Search

Formalization of the shared adaptive backtracking line-search procedure and its finite termination
lemma from `cas-sc-sample.tex` (Ting Li, Deren Han, Tanxing Wang,
Xingju Cai, `arXiv:2512.04575v1`), used by Algorithms 2 and 3.

## Main declarations

- `Papers.arxiv_2512_04575.lineSearchZ`: trial prediction point `z(γ) = x - γ • g x`.
- `Papers.arxiv_2512_04575.lineSearchRatio`: local Lipschitz ratio
  `γ * ‖g (z(γ)) - g x‖ / ‖z(γ) - x‖`.
- `Papers.arxiv_2512_04575.lineSearchGamma`: damped trial stepsize sequence `γ_l`.
- `Papers.arxiv_2512_04575.lineSearch_terminates`: finite termination for `L`-Lipschitz
  gradients when `0 < θ < 1`, `0 < ν`, and `0 < γ0`.
- `Papers.arxiv_2512_04575.lineSearchStopIndex`, `Papers.arxiv_2512_04575.lineSearchStep`:
  accepted stopping index and stepsize `h_k`, with positivity, acceptance ratio, stopping
  characterization, and sharp unconditional lower bound `lineSearchStep_ge_min`.

## Source correspondence

Read against `cas-sc-sample.tex`:

- Algorithm 2 / Algorithm 3 inner line search (`\label{eqn3-2}`, `\label{eqn3-16}`,
  `\label{eqn3-17}`): `lineSearchZ`, `lineSearchRatio`, `lineSearchGamma`,
  `lineSearchStopIndex`, `lineSearchStep`.
- `\label{lem3-1-1}`: `lineSearch_terminates`.
- `\label{lem3-1-2}` (sharp line-search lower bound): `lineSearchStep_ge_min`,
  `lineSearchStep_ge_min_of_one_le`.
-/

@[expose] public section

open Filter Topology

namespace Papers.arxiv_2512_04575

/-! ### Shared Adaptive Line Search -/

section LineSearch

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Trial prediction point `z(γ) = x - γ • g x` used in the adaptive line search. -/
def lineSearchZ (g : E → E) (x : E) (γ : ℝ) : E :=
  x - γ • g x

/-- Definitional equality for `lineSearchZ`. -/
lemma lineSearchZ_def (g : E → E) (x : E) (γ : ℝ) :
    lineSearchZ g x γ = x - γ • g x := rfl

/-- Displacement `z(γ) - x = -(γ • g x)` at trial stepsize `γ`. -/
@[simp]
lemma lineSearchZ_sub (g : E → E) (x : E) (γ : ℝ) :
    lineSearchZ g x γ - x = -(γ • g x) := by
  simp [lineSearchZ]

/-- Displacement `x - z(γ) = γ • g x` at trial stepsize `γ`. -/
@[simp]
lemma sub_lineSearchZ (g : E → E) (x : E) (γ : ℝ) :
    x - lineSearchZ g x γ = γ • g x := by
  simp [lineSearchZ]

/-- Local Lipschitz ratio `r(γ) = γ * ‖g (z(γ)) - g x‖ / ‖z(γ) - x‖` used in the line search. -/
noncomputable def lineSearchRatio (g : E → E) (x : E) (γ : ℝ) : ℝ :=
  γ * ‖g (lineSearchZ g x γ) - g x‖ / ‖lineSearchZ g x γ - x‖

/-- Definitional equality for `lineSearchRatio`. -/
lemma lineSearchRatio_def (g : E → E) (x : E) (γ : ℝ) :
    lineSearchRatio g x γ = γ * ‖g (lineSearchZ g x γ) - g x‖ / ‖lineSearchZ g x γ - x‖ := rfl

/-- Nonnegativity of `lineSearchRatio` for nonnegative trial stepsizes `0 ≤ γ`. -/
theorem lineSearchRatio_nonneg (g : E → E) (x : E) {γ : ℝ} (hγ : 0 ≤ γ) :
    0 ≤ lineSearchRatio g x γ :=
  div_nonneg (mul_nonneg hγ (norm_nonneg _)) (norm_nonneg _)

/-- At a stationary point `g x = 0`, the line-search ratio vanishes. -/
@[simp]
lemma lineSearchRatio_zero_grad (g : E → E) {x : E} (hg : g x = 0) (γ : ℝ) :
    lineSearchRatio g x γ = 0 := by
  simp [lineSearchRatio, lineSearchZ, hg]

/-- Simplification of `lineSearchRatio` when `0 < γ`. -/
theorem lineSearchRatio_eq_div (g : E → E) (x : E) {γ : ℝ} (hγ : 0 < γ) :
    lineSearchRatio g x γ = ‖g (lineSearchZ g x γ) - g x‖ / ‖g x‖ := by
  rw [lineSearchRatio, lineSearchZ_sub, norm_neg, norm_smul, Real.norm_of_nonneg hγ.le]
  exact mul_div_mul_left _ _ hγ.ne'

/-- When `lineSearchRatio g x γ` exceeds a nonnegative threshold `ν`, the gradient `g x` is
nonzero, `0 < γ`, and `lineSearchZ g x γ ≠ x`. -/
theorem ne_zero_of_nu_lt_lineSearchRatio {g : E → E} {x : E} {ν γ : ℝ} (hν : 0 ≤ ν)
    (hr : ν < lineSearchRatio g x γ) :
    g x ≠ 0 ∧ 0 < γ ∧ lineSearchZ g x γ ≠ x := by
  have hr_pos : 0 < lineSearchRatio g x γ := hν.trans_lt hr
  rw [lineSearchRatio] at hr_pos
  have hden_pos : 0 < ‖lineSearchZ g x γ - x‖ := by
    by_contra hden
    have hden0 : ‖lineSearchZ g x γ - x‖ = 0 := le_antisymm (not_lt.mp hden) (norm_nonneg _)
    rw [hden0, div_zero] at hr_pos
    exact lt_irrefl 0 hr_pos
  have hnum_pos : 0 < γ * ‖g (lineSearchZ g x γ) - g x‖ :=
    (div_pos_iff.mp hr_pos).elim (fun h ↦ h.1) (fun h ↦ absurd h.2 (not_lt.mpr (norm_nonneg _)))
  have hγ_pos : 0 < γ := by
    by_contra hγ
    have hmul : γ * ‖g (lineSearchZ g x γ) - g x‖ ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hγ) (norm_nonneg _)
    linarith
  have hz_ne : lineSearchZ g x γ ≠ x := sub_ne_zero.mp (norm_pos_iff.mp hden_pos)
  have hg_ne : g x ≠ 0 := by
    intro hg0
    simp [lineSearchZ, hg0] at hz_ne
  exact ⟨hg_ne, hγ_pos, hz_ne⟩

/-- Upper bound `lineSearchRatio g x γ ≤ γ * L` when `g` is `L`-Lipschitz (`0 ≤ L`) and
`0 ≤ γ`. -/
theorem lineSearchRatio_le_mul_of_lipschitz {g : E → E} {L : ℝ} (hL : 0 ≤ L)
    (hg : ∀ u v : E, ‖g u - g v‖ ≤ L * ‖u - v‖) (x : E) {γ : ℝ} (hγ : 0 ≤ γ) :
    lineSearchRatio g x γ ≤ γ * L := by
  by_cases hz : lineSearchZ g x γ = x
  · simp [lineSearchRatio, hz, mul_nonneg hγ hL]
  · have hden_pos : 0 < ‖lineSearchZ g x γ - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz)
    rw [lineSearchRatio, div_le_iff₀ hden_pos]
    calc
      γ * ‖g (lineSearchZ g x γ) - g x‖
          ≤ γ * (L * ‖lineSearchZ g x γ - x‖) := mul_le_mul_of_nonneg_left (hg _ _) hγ
      _ = γ * L * ‖lineSearchZ g x γ - x‖ := by ring

/-- Upper bound `lineSearchRatio g x γ ≤ γ * L` whenever `lineSearchRatio` exceeds a nonnegative
threshold `ν` and `g` satisfies the `L`-Lipschitz inequality (without assuming `0 ≤ L`). -/
theorem lineSearchRatio_le_mul_of_pos {g : E → E} {L : ℝ}
    (hg : ∀ u v : E, ‖g u - g v‖ ≤ L * ‖u - v‖) {x : E} {ν γ : ℝ} (hν : 0 ≤ ν)
    (hr : ν < lineSearchRatio g x γ) :
    lineSearchRatio g x γ ≤ γ * L := by
  obtain ⟨_, hγ_pos, hz_ne⟩ := ne_zero_of_nu_lt_lineSearchRatio hν hr
  have hden_pos : 0 < ‖lineSearchZ g x γ - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz_ne)
  rw [lineSearchRatio, div_le_iff₀ hden_pos]
  calc
    γ * ‖g (lineSearchZ g x γ) - g x‖
        ≤ γ * (L * ‖lineSearchZ g x γ - x‖) := mul_le_mul_of_nonneg_left (hg _ _) hγ_pos.le
    _ = γ * L * ‖lineSearchZ g x γ - x‖ := by ring

/-- Inner line-search trial stepsize sequence `γ_l` starting from `γ0`. -/
noncomputable def lineSearchGamma (g : E → E) (θ : ℝ) (x : E) (γ0 : ℝ) : ℕ → ℝ
  | 0 => γ0
  | l + 1 =>
    let γ := lineSearchGamma g θ x γ0 l
    γ * θ * min 1 (1 / lineSearchRatio g x γ)

/-- Initial trial stepsize in the line search equals `γ0`. -/
@[simp]
lemma lineSearchGamma_zero (g : E → E) (θ : ℝ) (x : E) (γ0 : ℝ) :
    lineSearchGamma g θ x γ0 0 = γ0 := rfl

/-- Recurrence for the line-search trial stepsize sequence. -/
@[simp]
lemma lineSearchGamma_succ (g : E → E) (θ : ℝ) (x : E) (γ0 : ℝ) (l : ℕ) :
    lineSearchGamma g θ x γ0 (l + 1) =
      lineSearchGamma g θ x γ0 l * θ *
        min 1 (1 / lineSearchRatio g x (lineSearchGamma g θ x γ0 l)) := rfl

/-- Nonnegativity and geometric upper bound `lineSearchGamma ... l ≤ θ ^ l * γ0`. -/
theorem lineSearchGamma_nonneg_and_le_pow (g : E → E) {θ : ℝ} (hθ : 0 ≤ θ) (x : E) {γ0 : ℝ}
    (hγ0 : 0 ≤ γ0) :
    ∀ l : ℕ, 0 ≤ lineSearchGamma g θ x γ0 l ∧ lineSearchGamma g θ x γ0 l ≤ θ ^ l * γ0
  | 0 => ⟨hγ0, by simp⟩
  | l + 1 => by
    obtain ⟨hl_nn, hl_le⟩ := lineSearchGamma_nonneg_and_le_pow g hθ x hγ0 l
    have hr_nn : 0 ≤ lineSearchRatio g x (lineSearchGamma g θ x γ0 l) :=
      lineSearchRatio_nonneg g x hl_nn
    have hmin_nn : 0 ≤ min 1 (1 / lineSearchRatio g x (lineSearchGamma g θ x γ0 l)) :=
      le_min zero_le_one (div_nonneg zero_le_one hr_nn)
    have hmin_le : min 1 (1 / lineSearchRatio g x (lineSearchGamma g θ x γ0 l)) ≤ 1 :=
      min_le_left _ _
    refine ⟨mul_nonneg (mul_nonneg hl_nn hθ) hmin_nn, ?_⟩
    calc lineSearchGamma g θ x γ0 l * θ *
          min 1 (1 / lineSearchRatio g x (lineSearchGamma g θ x γ0 l))
        ≤ lineSearchGamma g θ x γ0 l * θ * 1 :=
          mul_le_mul_of_nonneg_left hmin_le (mul_nonneg hl_nn hθ)
      _ ≤ (θ ^ l * γ0) * θ := by rw [mul_one]; exact mul_le_mul_of_nonneg_right hl_le hθ
      _ = θ ^ (l + 1) * γ0 := by ring

/-- Nonnegativity of every line-search trial stepsize `lineSearchGamma`. -/
theorem lineSearchGamma_nonneg (g : E → E) {θ : ℝ} (hθ : 0 ≤ θ) (x : E) {γ0 : ℝ}
    (hγ0 : 0 ≤ γ0) (l : ℕ) : 0 ≤ lineSearchGamma g θ x γ0 l :=
  (lineSearchGamma_nonneg_and_le_pow g hθ x hγ0 l).1

/-- Geometric upper bound `lineSearchGamma ... l ≤ θ ^ l * γ0`. -/
theorem lineSearchGamma_le_pow (g : E → E) {θ : ℝ} (hθ : 0 ≤ θ) (x : E) {γ0 : ℝ}
    (hγ0 : 0 ≤ γ0) (l : ℕ) : lineSearchGamma g θ x γ0 l ≤ θ ^ l * γ0 :=
  (lineSearchGamma_nonneg_and_le_pow g hθ x hγ0 l).2

/-- Successive decrease `lineSearchGamma ... (l + 1) ≤ lineSearchGamma ... l` when
`0 ≤ θ ≤ 1` and `0 ≤ γ0`. -/
theorem lineSearchGamma_succ_le (g : E → E) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (x : E)
    {γ0 : ℝ} (hγ0 : 0 ≤ γ0) (l : ℕ) :
    lineSearchGamma g θ x γ0 (l + 1) ≤ lineSearchGamma g θ x γ0 l := by
  have hl_nn := lineSearchGamma_nonneg g hθ0 x hγ0 l
  calc lineSearchGamma g θ x γ0 (l + 1)
      ≤ lineSearchGamma g θ x γ0 l * θ * 1 :=
        mul_le_mul_of_nonneg_left (min_le_left _ _) (mul_nonneg hl_nn hθ0)
    _ ≤ lineSearchGamma g θ x γ0 l * 1 * 1 := by
        rw [mul_one, mul_one]; exact mul_le_mul_of_nonneg_left hθ1 hl_nn
    _ = lineSearchGamma g θ x γ0 l := by ring

/-- Monotone decrease of `lineSearchGamma` in the inner step index `l`. -/
theorem lineSearchGamma_antitone (g : E → E) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (x : E)
    {γ0 : ℝ} (hγ0 : 0 ≤ γ0) : Antitone (lineSearchGamma g θ x γ0) :=
  antitone_nat_of_succ_le (lineSearchGamma_succ_le g hθ0 hθ1 x hγ0)

/-- Strict positivity of `lineSearchGamma ... l` whenever all preceding ratios are positive. -/
theorem lineSearchGamma_pos_of_forall_pos (g : E → E) {θ : ℝ} (hθ : 0 < θ) (x : E) {γ0 : ℝ}
    (hγ0 : 0 < γ0) :
    ∀ l : ℕ, (∀ j < l, 0 < lineSearchRatio g x (lineSearchGamma g θ x γ0 j)) →
      0 < lineSearchGamma g θ x γ0 l
  | 0, _ => hγ0
  | l + 1, hpos => by
    have hl_pos := lineSearchGamma_pos_of_forall_pos g hθ x hγ0 l fun j hj ↦
      hpos j (Nat.lt_succ_of_lt hj)
    have hr_pos := hpos l (Nat.lt_succ_self l)
    exact mul_pos (mul_pos hl_pos hθ) (lt_min zero_lt_one (div_pos zero_lt_one hr_pos))

/-- **Finite termination of the adaptive line search**: if `g` is `L`-Lipschitz, `0 < θ < 1`,
`0 < ν`, and `0 < γ0`, then there exists an inner index `l` satisfying `lineSearchRatio ≤ ν`. -/
theorem lineSearch_terminates {g : E → E} {L : ℝ} (hg : ∀ u v : E, ‖g u - g v‖ ≤ L * ‖u - v‖)
    {θ ν : ℝ} (hθ_pos : 0 < θ) (hθ_lt : θ < 1) (hν_pos : 0 < ν) (x : E)
    {γ0 : ℝ} (hγ0_pos : 0 < γ0) :
    ∃ l : ℕ, lineSearchRatio g x (lineSearchGamma g θ x γ0 l) ≤ ν := by
  by_contra hfail
  push Not at hfail
  have h0_bound := lineSearchRatio_le_mul_of_pos hg hν_pos.le (hfail 0)
  have hL_pos : 0 < L :=
    (mul_pos_iff_of_pos_left hγ0_pos).mp ((hν_pos.trans (hfail 0)).trans_le h0_bound)
  have hlower : ∀ l : ℕ, ν < θ ^ l * γ0 * L := fun l ↦ by
    have hmul := lineSearchRatio_le_mul_of_pos hg hν_pos.le (hfail l)
    have hpow := mul_le_mul_of_nonneg_right (lineSearchGamma_le_pow g hθ_pos.le x hγ0_pos.le l)
      hL_pos.le
    linarith [hfail l]
  have htend : Tendsto (fun l : ℕ ↦ θ ^ l * γ0 * L) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (((tendsto_pow_atTop_nhds_zero_of_lt_one hθ_pos.le hθ_lt).mul_const γ0).mul_const L)
  have hle0 : ν ≤ 0 := ge_of_tendsto htend (Eventually.of_forall fun l ↦ (hlower l).le)
  linarith

/-- Inner stopping index selected by the adaptive line search. -/
noncomputable def lineSearchStopIndex (g : E → E) (θ ν : ℝ) (x : E) (γ0 : ℝ) : ℕ := by
  classical
  exact if h : ∃ l : ℕ, lineSearchRatio g x (lineSearchGamma g θ x γ0 l) ≤ ν then Nat.find h else 0

/-- Definitional formula for `lineSearchStopIndex`. -/
lemma lineSearchStopIndex_def (g : E → E) (θ ν : ℝ) (x : E) (γ0 : ℝ) :
    lineSearchStopIndex g θ ν x γ0 = by
      classical
      exact if h : ∃ l : ℕ, lineSearchRatio g x (lineSearchGamma g θ x γ0 l) ≤ ν then
        Nat.find h else 0 := rfl

/-- Accepted stepsize `h_k` returned by the adaptive line search. -/
noncomputable def lineSearchStep (g : E → E) (θ ν : ℝ) (x : E) (γ0 : ℝ) : ℝ :=
  lineSearchGamma g θ x γ0 (lineSearchStopIndex g θ ν x γ0)

/-- Definitional formula for `lineSearchStep`. -/
lemma lineSearchStep_def (g : E → E) (θ ν : ℝ) (x : E) (γ0 : ℝ) :
    lineSearchStep g θ ν x γ0 = lineSearchGamma g θ x γ0 (lineSearchStopIndex g θ ν x γ0) := rfl

/-- The accepted line-search stepsize `lineSearchStep` is strictly positive whenever `0 < θ`,
`0 < ν`, and `0 < γ0`. -/
theorem lineSearchStep_pos (g : E → E) {θ ν : ℝ} (hθ : 0 < θ) (hν : 0 < ν) (x : E)
    {γ0 : ℝ} (hγ0 : 0 < γ0) :
    0 < lineSearchStep g θ ν x γ0 := by
  classical
  rw [lineSearchStep, lineSearchStopIndex]
  split_ifs with h
  · exact lineSearchGamma_pos_of_forall_pos g hθ x hγ0 (Nat.find h) fun j hj ↦
      hν.trans (not_le.mp (Nat.find_min h hj))
  · exact hγ0

/-- The accepted line-search stepsize never exceeds its initial trial value `γ0` when
`0 ≤ θ ≤ 1` and `0 ≤ γ0`. -/
theorem lineSearchStep_le_init (g : E → E) {θ ν : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (x : E)
    {γ0 : ℝ} (hγ0 : 0 ≤ γ0) :
    lineSearchStep g θ ν x γ0 ≤ γ0 :=
  lineSearchGamma_antitone g hθ0 hθ1 x hγ0 (Nat.zero_le _)

/-- Under `L`-Lipschitz continuity of `g`, `lineSearchStep` satisfies the acceptance condition
`lineSearchRatio ≤ ν`. -/
theorem lineSearchStep_ratio_le {g : E → E} {L : ℝ} (hg : ∀ u v : E, ‖g u - g v‖ ≤ L * ‖u - v‖)
    {θ ν : ℝ} (hθ_pos : 0 < θ) (hθ_lt : θ < 1) (hν_pos : 0 < ν) (x : E)
    {γ0 : ℝ} (hγ0_pos : 0 < γ0) :
    lineSearchRatio g x (lineSearchStep g θ ν x γ0) ≤ ν := by
  classical
  have hex := lineSearch_terminates hg hθ_pos hθ_lt hν_pos x hγ0_pos
  rw [lineSearchStep, lineSearchStopIndex]
  split_ifs
  exact Nat.find_spec hex

/-- Product form of the accepted line-search condition:
`h_k * ‖g (z(h_k)) - g x‖ ≤ ν * ‖z(h_k) - x‖`. -/
theorem lineSearchStep_norm_grad_sub_le {g : E → E} {L : ℝ}
    (hg : ∀ u v : E, ‖g u - g v‖ ≤ L * ‖u - v‖)
    {θ ν : ℝ} (hθ_pos : 0 < θ) (hθ_lt : θ < 1) (hν_pos : 0 < ν) (x : E)
    {γ0 : ℝ} (hγ0_pos : 0 < γ0) :
    lineSearchStep g θ ν x γ0 * ‖g (lineSearchZ g x (lineSearchStep g θ ν x γ0)) - g x‖ ≤
      ν * ‖lineSearchZ g x (lineSearchStep g θ ν x γ0) - x‖ := by
  have hrat := lineSearchStep_ratio_le hg hθ_pos hθ_lt hν_pos x hγ0_pos
  by_cases hz : lineSearchZ g x (lineSearchStep g θ ν x γ0) = x
  · simp [hz]
  · exact (div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hz))).mp hrat

/-- Gradient-norm difference bound at the accepted line-search stepsize:
`‖g (z(h_k)) - g x‖ ≤ ν * ‖g x‖`. -/
theorem lineSearchStep_norm_grad_diff_le {g : E → E} {L : ℝ}
    (hg : ∀ u v : E, ‖g u - g v‖ ≤ L * ‖u - v‖)
    {θ ν : ℝ} (hθ_pos : 0 < θ) (hθ_lt : θ < 1) (hν_pos : 0 < ν) (x : E)
    {γ0 : ℝ} (hγ0_pos : 0 < γ0) :
    ‖g (lineSearchZ g x (lineSearchStep g θ ν x γ0)) - g x‖ ≤ ν * ‖g x‖ := by
  have hstep_pos := lineSearchStep_pos g hθ_pos hν_pos x hγ0_pos
  have hmul := lineSearchStep_norm_grad_sub_le hg hθ_pos hθ_lt hν_pos x hγ0_pos
  rw [lineSearchZ_sub, norm_neg, norm_smul, Real.norm_of_nonneg hstep_pos.le] at hmul
  exact le_of_mul_le_mul_left (by linarith :
    lineSearchStep g θ ν x γ0 * ‖g (lineSearchZ g x (lineSearchStep g θ ν x γ0)) - g x‖ ≤
      lineSearchStep g θ ν x γ0 * (ν * ‖g x‖)) hstep_pos

/-- Characterization of `lineSearchStopIndex` as either `0` or `l + 1` where index `l` failed
the threshold condition `lineSearchRatio ≤ ν`. -/
theorem lineSearchStopIndex_eq_zero_or_succ {g : E → E} {L : ℝ}
    (hg : ∀ u v : E, ‖g u - g v‖ ≤ L * ‖u - v‖)
    {θ ν : ℝ} (hθ_pos : 0 < θ) (hθ_lt : θ < 1) (hν_pos : 0 < ν) (x : E)
    {γ0 : ℝ} (hγ0_pos : 0 < γ0) :
    (lineSearchStopIndex g θ ν x γ0 = 0 ∧ lineSearchRatio g x γ0 ≤ ν) ∨
      ∃ l : ℕ, lineSearchStopIndex g θ ν x γ0 = l + 1 ∧
        ν < lineSearchRatio g x (lineSearchGamma g θ x γ0 l) ∧
        lineSearchRatio g x (lineSearchGamma g θ x γ0 (l + 1)) ≤ ν := by
  classical
  have hex := lineSearch_terminates hg hθ_pos hθ_lt hν_pos x hγ0_pos
  have hidx : lineSearchStopIndex g θ ν x γ0 = Nat.find hex := by
    rw [lineSearchStopIndex]; split_ifs; rfl
  cases hfind : Nat.find hex with
  | zero => exact Or.inl ⟨hidx.trans hfind, by simpa [hfind] using Nat.find_spec hex⟩
  | succ l =>
    exact Or.inr ⟨l, hidx.trans hfind,
      not_le.mp (Nat.find_min hex (by rw [hfind]; exact Nat.lt_succ_self l)),
      by simpa [hfind] using Nat.find_spec hex⟩

/-- Characterization of `lineSearchStep` as either the initial stepsize `γ0` or one backtracking
update after a failed trial `γ_l`. -/
theorem lineSearchStep_eq_init_or_succ {g : E → E} {L : ℝ}
    (hg : ∀ u v : E, ‖g u - g v‖ ≤ L * ‖u - v‖)
    {θ ν : ℝ} (hθ_pos : 0 < θ) (hθ_lt : θ < 1) (hν_pos : 0 < ν) (x : E)
    {γ0 : ℝ} (hγ0_pos : 0 < γ0) :
    (lineSearchStep g θ ν x γ0 = γ0 ∧ lineSearchRatio g x γ0 ≤ ν) ∨
      ∃ l : ℕ, lineSearchStep g θ ν x γ0 = lineSearchGamma g θ x γ0 (l + 1) ∧
        ν < lineSearchRatio g x (lineSearchGamma g θ x γ0 l) ∧
        lineSearchRatio g x (lineSearchStep g θ ν x γ0) ≤ ν := by
  rcases lineSearchStopIndex_eq_zero_or_succ hg hθ_pos hθ_lt hν_pos x hγ0_pos with
    ⟨h0, hr0⟩ | ⟨l, hl, hr_fail, hr_ok⟩
  · exact Or.inl ⟨by simp [lineSearchStep, h0], hr0⟩
  · exact Or.inr ⟨l, by simp [lineSearchStep, hl], hr_fail,
      by simpa [lineSearchStep, hl] using hr_ok⟩

/-- Sharp unconditional lower bound on the accepted line-search stepsize `lineSearchStep` for any
`L`-Lipschitz gradient field (`0 < L`), whenever `underlineH ≤ γ0 ≤ overlineH`:
`min underlineH (min (ν * θ / L) (ν * θ / (overlineH * L ^ 2))) ≤ lineSearchStep`. -/
theorem lineSearchStep_ge_min {g : E → E} {L : ℝ} (hL_pos : 0 < L)
    (hg : ∀ u v : E, ‖g u - g v‖ ≤ L * ‖u - v‖)
    {θ ν : ℝ} (hθ_pos : 0 < θ) (hθ_lt : θ < 1) (hν_pos : 0 < ν) (x : E)
    {underlineH γ0 overlineH : ℝ} (hlo : underlineH ≤ γ0) (hγ0_pos : 0 < γ0)
    (hhi : γ0 ≤ overlineH) :
    min underlineH (min (ν * θ / L) (ν * θ / (overlineH * L ^ 2))) ≤
      lineSearchStep g θ ν x γ0 := by
  rcases lineSearchStep_eq_init_or_succ hg hθ_pos hθ_lt hν_pos x hγ0_pos with
    ⟨heq, _⟩ | ⟨l, heq, hr_fail, _⟩
  · exact (min_le_left _ _).trans (hlo.trans_eq heq.symm)
  · have h_over_pos : 0 < overlineH := hγ0_pos.trans_le hhi
    have hr_le := lineSearchRatio_le_mul_of_pos hg hν_pos.le hr_fail
    have hr_pos : 0 < lineSearchRatio g x (lineSearchGamma g θ x γ0 l) := hν_pos.trans hr_fail
    have hγ_gt : ν / L < lineSearchGamma g θ x γ0 l :=
      (div_lt_iff₀ hL_pos).mpr (hr_fail.trans_le hr_le)
    have hγ_le_over : lineSearchGamma g θ x γ0 l ≤ overlineH :=
      (lineSearchGamma_antitone g hθ_pos.le hθ_lt.le x hγ0_pos.le (Nat.zero_le l)).trans hhi
    have hrat_le_over : lineSearchRatio g x (lineSearchGamma g θ x γ0 l) ≤ overlineH * L :=
      hr_le.trans (mul_le_mul_of_nonneg_right hγ_le_over hL_pos.le)
    have hmin_ge : min 1 (1 / (overlineH * L)) ≤
        min 1 (1 / lineSearchRatio g x (lineSearchGamma g θ x γ0 l)) :=
      min_le_min_left 1 (one_div_le_one_div_of_le hr_pos hrat_le_over)
    have hmin_pos : 0 < min 1 (1 / lineSearchRatio g x (lineSearchGamma g θ x γ0 l)) :=
      lt_min zero_lt_one (div_pos zero_lt_one hr_pos)
    have hstep_gt : (ν / L) * θ * min 1 (1 / lineSearchRatio g x (lineSearchGamma g θ x γ0 l)) <
        lineSearchStep g θ ν x γ0 := by
      rw [heq, lineSearchGamma_succ]
      exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hγ_gt hθ_pos) hmin_pos
    have hlow_le : min (ν * θ / L) (ν * θ / (overlineH * L ^ 2)) ≤
        (ν / L) * θ * min 1 (1 / lineSearchRatio g x (lineSearchGamma g θ x γ0 l)) := by
      have hprod : (ν / L) * θ * min 1 (1 / (overlineH * L)) =
          min (ν * θ / L) (ν * θ / (overlineH * L ^ 2)) := by
        rw [mul_min_of_nonneg _ _ (mul_nonneg (div_nonneg hν_pos.le hL_pos.le) hθ_pos.le)]
        have h1 : (ν / L) * θ * 1 = ν * θ / L := by ring
        have h2 : (ν / L) * θ * (1 / (overlineH * L)) = ν * θ / (overlineH * L ^ 2) := by
          field_simp [hL_pos.ne', h_over_pos.ne']
        rw [h1, h2]
      rw [← hprod]
      exact mul_le_mul_of_nonneg_left hmin_ge
        (mul_nonneg (div_nonneg hν_pos.le hL_pos.le) hθ_pos.le)
    exact (min_le_right _ _).trans (hlow_le.trans hstep_gt.le)

/-- Under the extra assumption `1 ≤ overlineH * L`, `lineSearchStep` satisfies the simplified
lower bound `min underlineH (ν * θ / (overlineH * L ^ 2)) ≤ lineSearchStep`. -/
theorem lineSearchStep_ge_min_of_one_le {g : E → E} {L : ℝ} (hL_pos : 0 < L)
    (hg : ∀ u v : E, ‖g u - g v‖ ≤ L * ‖u - v‖)
    {θ ν : ℝ} (hθ_pos : 0 < θ) (hθ_lt : θ < 1) (hν_pos : 0 < ν) (x : E)
    {underlineH γ0 overlineH : ℝ} (hlo : underlineH ≤ γ0) (hγ0_pos : 0 < γ0) (hhi : γ0 ≤ overlineH)
    (h1oL : 1 ≤ overlineH * L) :
    min underlineH (ν * θ / (overlineH * L ^ 2)) ≤ lineSearchStep g θ ν x γ0 := by
  have h_over_pos : 0 < overlineH := hγ0_pos.trans_le hhi
  have hle : ν * θ / (overlineH * L ^ 2) ≤ ν * θ / L := by
    have hL2 : L ≤ overlineH * L ^ 2 := by nlinarith
    exact div_le_div_of_nonneg_left (mul_nonneg hν_pos.le hθ_pos.le) hL_pos hL2
  simpa [min_eq_right hle] using
    lineSearchStep_ge_min hL_pos hg hθ_pos hθ_lt hν_pos x hlo hγ0_pos hhi

end LineSearch

end Papers.arxiv_2512_04575
