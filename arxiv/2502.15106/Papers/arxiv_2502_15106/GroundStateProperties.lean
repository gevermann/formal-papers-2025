/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2502_15106.Defs

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Papers.arxiv_2502_15106.Nonlinearity
import Papers.arxiv_2502_15106.QuadraticAndInfimum
import Papers.arxiv_2502_15106.VariationalCritical

/-!
# Higher-Order Boussinesq System: Uniform Ground-State Bounds and Envelope Derivative

Uniform bounds on the ground-state action `S(ω)` and on the cross-coupling functionals
`I_{2,ω}(u)` and `I₂(u)` over ground states `u ∈ G_ω`, together with the sharp first-order
envelope bound and differentiability-point derivative formula for `ω ↦ S(ω)` for
Capistrano-Filho, Muñoz, and Quintero (`arXiv:2502.15106`, `5-KdV-existence-numerics-R2.tex`,
Lemma 2.10 `\label{estd}`).

## Main declarations

* `Papers.arxiv_2502_15106.abs_I₂_le_mul_norm_sq`: quadratic bound
  `|I₂(u)| ≤ (1 / 2) max {1, |b|, |b₂|} ‖u‖_X²`.
* `Papers.arxiv_2502_15106.lemma_2_10_i`: uniform upper bound `0 < S(ω) ≤ C_S` for all
  `|ω| < omegaMax` under assumptions (a)–(c).
* `Papers.arxiv_2502_15106.lemma_2_10_ii_abs_le`,
  `Papers.arxiv_2502_15106.lemma_2_10_ii_repaired`: uniform bounds on `|I_{2,ω}(u)|`, `|I₂(u)|`,
  and `‖u‖_X` for ground states `u ∈ G_ω` on `|ω| ≤ ω₀` (`0 ≤ ω₀ < omegaMax`) and on
  `[ω₁, ω₂] ⊂ (0, omegaMax)`.
* `Papers.arxiv_2502_15106.lemma_2_10_iii_envelope_upper`: sharp first-order upper envelope
  bound `S(ω') ≤ S(ω) - (ω' - ω) I₂(u) + ε |ω' - ω|` near `ω` for every `u ∈ G_ω`.
* `Papers.arxiv_2502_15106.lemma_2_10_iii_left_slope_lower`,
  `Papers.arxiv_2502_15106.lemma_2_10_iii_right_slope_upper`,
  `Papers.arxiv_2502_15106.lemma_2_10_iii_hasDerivWithinAt_Iio_ge`,
  `Papers.arxiv_2502_15106.lemma_2_10_iii_hasDerivWithinAt_Ioi_le`: one-sided
  difference-quotient and one-sided derivative inequalities for `S` at `ω`.
* `Papers.arxiv_2502_15106.lemma_2_10_iii_hasDerivAt_of_differentiableAt`,
  `Papers.arxiv_2502_15106.lemma_2_10_iii_deriv_of_differentiableAt`: exact derivative identity
  `S'(ω) = -I₂(u)` at every differentiability point `ω` of `S` for every `u ∈ G_ω`.

## Source correspondence

* `5-KdV-existence-numerics-R2.tex` (`arXiv:2502.15106`):
  * Lemma 2.10 (i) (`\label{estd}`, lines 839–842, 850–854): `lemma_2_10_i`.
  * Lemma 2.10 (ii) (`\label{estd}`, lines 844, 856–864): `lemma_2_10_ii_abs_le`,
    `lemma_2_10_ii_repaired`.
  * Lemma 2.10 (iii) (`\label{estd}`, lines 846, 867–920): `lemma_2_10_iii_envelope_upper`,
    `lemma_2_10_iii_left_slope_lower`, `lemma_2_10_iii_right_slope_upper`,
    `lemma_2_10_iii_hasDerivWithinAt_Iio_ge`, `lemma_2_10_iii_hasDerivWithinAt_Ioi_le`,
    `lemma_2_10_iii_hasDerivAt_of_differentiableAt`,
    `lemma_2_10_iii_deriv_of_differentiableAt`.

## Formalization Notes

* In Lemma 2.10 (i) (line 850), the proof chooses `(ψ, 0)` satisfying `I₁(ψ, 0) = N(ψ, 0)`,
  which need not exist for cross-coupled nonlinearities with `N(ψ, 0) = 0`; the statement of
  Lemma 2.10 (i) remains unconditionally true under assumptions (a)–(c) by scaling any witness
  `u₀ ∈ X` with `K(u₀) > 0` by an `ω`-independent factor `α ≥ 1`.
* In Lemma 2.10 (ii) (line 844), the condition `0 < ω₁ < ω₂ < 1` is insufficient when
  `omegaMax < 1`, because coercivity of `I_ω` fails at `|ω| ≥ omegaMax`; `lemma_2_10_ii_repaired`
  states the sharp condition `0 < ω₁ < ω₂ < omegaMax` (and `lemma_2_10_ii_abs_le` covers
  `|ω| ≤ ω₀ < omegaMax`).
* In Lemma 2.10 (iii) (lines 846, 908–920), the unconditional differentiability claim
  `S'(ω) = -I₂(u)` for all `u ∈ G_ω` can fail when `I₂` is non-constant on `G_ω` (causing a
  kink in `S`); `lemma_2_10_iii_envelope_upper` and the one-sided derivative bounds hold
  unconditionally for every `u ∈ G_ω`, and `lemma_2_10_iii_hasDerivAt_of_differentiableAt`
  establishes `S'(ω) = -I₂(u)` at every differentiability point of `S`.
-/

public section

noncomputable section

open ContinuousLinearMap Filter MeasureTheory Set TauCeti TopologicalSpace
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2502_15106

/-! ### Quadratic Cross-Term Bound and Upper Coercivity Monotonicity -/

private lemma coercivityConstM2_mono_abs {a b c a₂ b₂ c₂ ω₁ ω₂ : ℝ} (hb : 0 ≤ b) (hb₂ : 0 ≤ b₂)
    (hω : |ω₁| ≤ |ω₂|) :
    coercivityConstM2 a b c a₂ b₂ c₂ ω₁ ≤ coercivityConstM2 a b c a₂ b₂ c₂ ω₂ := by
  rw [coercivityConstM2_def, coercivityConstM2_def]
  have hbw : b * |ω₁| ≤ b * |ω₂| := mul_le_mul_of_nonneg_left hω hb
  have hb2w : b₂ * |ω₁| ≤ b₂ * |ω₂| := mul_le_mul_of_nonneg_left hω hb₂
  exact max_le_max (by linarith) (max_le_max (by linarith) (max_le_max (by linarith)
    (max_le_max (by linarith) (by linarith))))

/-- Quadratic upper bound on the cross-coupling functional `I₂`:
`|I₂(ψ, v)| ≤ (1 / 2) max {1, |b|, |b₂|} ‖(ψ, v)‖_X²`. -/
theorem abs_I₂_le_mul_norm_sq (b b₂ : ℝ) (u : EnergySpace) :
    |I₂ b b₂ u| ≤ (1 / 2) * max 1 (max |b| |b₂|) * ‖u‖ ^ 2 := by
  have hin : ∀ (f g : Lp ℝ 2 (volume : Measure ℝ)),
      |⟪f, g⟫_ℝ| ≤ (1 / 2) * (‖f‖ ^ 2 + ‖g‖ ^ 2) := fun f g ↦ by
    have hcs : |⟪f, g⟫_ℝ| ≤ ‖f‖ * ‖g‖ := abs_real_inner_le_norm f g
    nlinarith [sq_nonneg (‖f‖ - ‖g‖)]
  have h0 := hin (h2ValueL u.fst) (h2ValueL u.snd)
  have h1 := hin (h2DerivL u.fst) (h2DerivL u.snd)
  have h2 := hin (h2SecondDerivL u.fst) (h2SecondDerivL u.snd)
  set C_b := max (1 : ℝ) (max |b| |b₂|)
  have hC1 : 1 ≤ C_b := le_max_left _ _
  have hCb : |b| ≤ C_b := (le_max_left _ _).trans (le_max_right _ _)
  have hCb2 : |b₂| ≤ C_b := (le_max_right _ _).trans (le_max_right _ _)
  have ht0 : |⟪h2ValueL u.fst, h2ValueL u.snd⟫_ℝ| ≤
      (1 / 2) * C_b * (‖h2ValueL u.fst‖ ^ 2 + ‖h2ValueL u.snd‖ ^ 2) := by
    nlinarith [sq_nonneg ‖h2ValueL u.fst‖, sq_nonneg ‖h2ValueL u.snd‖]
  have ht1 : |b * ⟪h2DerivL u.fst, h2DerivL u.snd⟫_ℝ| ≤
      (1 / 2) * C_b * (‖h2DerivL u.fst‖ ^ 2 + ‖h2DerivL u.snd‖ ^ 2) := by
    rw [abs_mul]
    have hm := mul_le_mul_of_nonneg_left h1 (abs_nonneg b)
    nlinarith [sq_nonneg ‖h2DerivL u.fst‖, sq_nonneg ‖h2DerivL u.snd‖]
  have ht2 : |b₂ * ⟪h2SecondDerivL u.fst, h2SecondDerivL u.snd⟫_ℝ| ≤
      (1 / 2) * C_b * (‖h2SecondDerivL u.fst‖ ^ 2 + ‖h2SecondDerivL u.snd‖ ^ 2) := by
    rw [abs_mul]
    have hm := mul_le_mul_of_nonneg_left h2 (abs_nonneg b₂)
    nlinarith [sq_nonneg ‖h2SecondDerivL u.fst‖, sq_nonneg ‖h2SecondDerivL u.snd‖]
  rw [I₂_def, norm_sq_energySpace_eq_six]
  have htri : |⟪h2ValueL u.fst, h2ValueL u.snd⟫_ℝ + b * ⟪h2DerivL u.fst, h2DerivL u.snd⟫_ℝ +
      b₂ * ⟪h2SecondDerivL u.fst, h2SecondDerivL u.snd⟫_ℝ| ≤
      |⟪h2ValueL u.fst, h2ValueL u.snd⟫_ℝ| + |b * ⟪h2DerivL u.fst, h2DerivL u.snd⟫_ℝ| +
      |b₂ * ⟪h2SecondDerivL u.fst, h2SecondDerivL u.snd⟫_ℝ| :=
    (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  linarith

/-! ### Uniform Upper Bound on `S(ω)` -/

/-- Uniform positivity and upper bound on the ground-state action `S(ω)` for all admissible wave
speeds `|ω| < omegaMax` under assumptions (a)–(c). -/
theorem lemma_2_10_i
    {a b c a₂ b₂ c₂ : ℝ} {F : R4 → ℝ} {p q₁ q₂ C : ℝ}
    (hb : 0 < b) (hb₂ : 0 < b₂)
    (hF : ContDiff ℝ 2 F) (hF0 : F 0 = 0) (hp : 0 < p)
    (hFa : ∀ w : R4, (p + 2) * radialDeriv F w ≤ radialDeriv (radialDeriv F) w)
    (hq₁ : 0 < q₁) (hq₁₂ : q₁ ≤ q₂) (hC : 0 < C)
    (hFb : ∀ w : R4, ‖fderiv ℝ (fderiv ℝ F) w‖ ≤ C * (‖w‖ ^ q₁ + ‖w‖ ^ q₂))
    (hFc : ∃ u : EnergySpace, 0 < K F u) :
    ∃ C_S > 0, ∀ ω : ℝ, |ω| < omegaMax a b c a₂ b₂ c₂ →
      0 < Sω a b c a₂ b₂ c₂ ω F ∧ Sω a b c a₂ b₂ c₂ ω F ≤ C_S := by
  obtain ⟨u₀, hu₀K⟩ := hFc
  have hp2 : 0 < p + 2 := by linarith
  have hu₀N : 0 < N F u₀ :=
    (mul_pos hp2 hu₀K).trans_le (lemma_2_1_v hF hp hFa hq₁ hq₁₂ hC hFb hF0 u₀)
  have hu₀_ne : u₀ ≠ 0 := by
    rintro rfl
    rw [K_zero hF0] at hu₀K
    linarith
  set B₀ := coercivityConstM2 a b c a₂ b₂ c₂ 1 * ‖u₀‖ ^ 2
  have hB₀ : 0 ≤ B₀ := mul_nonneg (coercivityConstM2_pos a b c a₂ b₂ c₂ 1).le (sq_nonneg _)
  set α := max 1 ((B₀ / N F u₀) ^ (1 / p))
  have hα_ge : 1 ≤ α := le_max_left _ _
  have hα_pos : 0 < α := lt_of_lt_of_le zero_lt_one hα_ge
  have hαu_ne : α • u₀ ≠ 0 := smul_ne_zero hα_pos.ne' hu₀_ne
  have hα_pow : B₀ / N F u₀ ≤ α ^ p := by
    have hdiv_nn : 0 ≤ B₀ / N F u₀ := div_nonneg hB₀ hu₀N.le
    calc B₀ / N F u₀ = ((B₀ / N F u₀) ^ (1 / p)) ^ p := by
          rw [← Real.rpow_mul hdiv_nn, one_div_mul_cancel hp.ne', Real.rpow_one]
      _ ≤ α ^ p := Real.rpow_le_rpow (Real.rpow_nonneg hdiv_nn _) (le_max_right _ _) hp.le
  have hB₀_le : B₀ ≤ α ^ p * N F u₀ := (div_le_iff₀ hu₀N).mp hα_pow
  have hα_split : α ^ (p + 2) = α ^ 2 * α ^ p := by
    rw [add_comm, Real.rpow_add hα_pos, Real.rpow_two]
  set C_S := max 1
    (p / (2 * (p + 2)) * (α ^ 2 * B₀) + (1 / (p + 2)) * N F (α • u₀) - K F (α • u₀))
  have hCS_pos : 0 < C_S := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨C_S, hCS_pos, fun ω hω ↦
    ⟨Sω_pos hb hb₂ hω hF hF0 hp hFa hq₁ hq₁₂ hC hFb ⟨u₀, hu₀K⟩, ?_⟩⟩
  have hω_le_one : |ω| ≤ |(1 : ℝ)| := by
    rw [abs_one]
    exact (abs_lt_one_of_lt_omegaMax hω).le
  have hIω_le : Iω a b c a₂ b₂ c₂ ω u₀ ≤ B₀ := by
    have hhi := (lemma_2_3_i hb hb₂ hω u₀).2.2
    have hm2 := coercivityConstM2_mono_abs (a := a) (c := c) (a₂ := a₂) (c₂ := c₂)
      hb.le hb₂.le hω_le_one
    exact hhi.trans (mul_le_mul_of_nonneg_right hm2 (sq_nonneg ‖u₀‖))
  have hP_le : Pω a b c a₂ b₂ c₂ ω F (α • u₀) ≤ 0 := by
    rw [Pω_def, Iω_smul]
    have hNge := lemma_2_1_iv_ge hF hp hFa hq₁ hq₁₂ hC hFb hα_ge u₀
    have h1 : α ^ 2 * Iω a b c a₂ b₂ c₂ ω u₀ ≤ α ^ 2 * (α ^ p * N F u₀) :=
      mul_le_mul_of_nonneg_left (hIω_le.trans hB₀_le) (sq_nonneg α)
    linarith [show α ^ 2 * (α ^ p * N F u₀) = α ^ (p + 2) * N F u₀ by rw [hα_split]; ring]
  have hS_le := Sω_le_Jωp_of_Pω_le_zero hb hb₂ hω hF hF0 hp hFa hq₁ hq₁₂ hC hFb hαu_ne hP_le
  rw [Jωp_eq_split hp2.ne', Iω_smul] at hS_le
  have hquad : p / (2 * (p + 2)) * (α ^ 2 * Iω a b c a₂ b₂ c₂ ω u₀) ≤
      p / (2 * (p + 2)) * (α ^ 2 * B₀) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hIω_le (sq_nonneg α)) (by positivity)
  have hle_rhs : p / (2 * (p + 2)) * (α ^ 2 * Iω a b c a₂ b₂ c₂ ω u₀) +
      (1 / (p + 2)) * N F (α • u₀) - K F (α • u₀) ≤ C_S :=
    (by linarith : _ ≤ p / (2 * (p + 2)) * (α ^ 2 * B₀) +
      (1 / (p + 2)) * N F (α • u₀) - K F (α • u₀)).trans (le_max_right _ _)
  exact hS_le.trans hle_rhs

/-! ### Uniform Bounds on Ground States on Compact Subsets of `(-omegaMax, omegaMax)` -/

/-- Symmetric uniform bound on `|I_{2,ω}(u)|`, `|I₂(u)|`, and `‖u‖_X` over ground states
`u ∈ G_ω` for all `|ω| ≤ ω₀` with `0 ≤ ω₀ < omegaMax`. -/
theorem lemma_2_10_ii_abs_le
    {a b c a₂ b₂ c₂ : ℝ} {F : R4 → ℝ} {p q₁ q₂ C : ℝ}
    (hb : 0 < b) (hb₂ : 0 < b₂)
    (hF : ContDiff ℝ 2 F) (hF0 : F 0 = 0) (hp : 0 < p)
    (hFa : ∀ w : R4, (p + 2) * radialDeriv F w ≤ radialDeriv (radialDeriv F) w)
    (hq₁ : 0 < q₁) (hq₁₂ : q₁ ≤ q₂) (hC : 0 < C)
    (hFb : ∀ w : R4, ‖fderiv ℝ (fderiv ℝ F) w‖ ≤ C * (‖w‖ ^ q₁ + ‖w‖ ^ q₂))
    (hFc : ∃ u : EnergySpace, 0 < K F u)
    {ω₀ : ℝ} (hω₀_nonneg : 0 ≤ ω₀) (hω₀ : ω₀ < omegaMax a b c a₂ b₂ c₂) :
    ∃ M > 0, ∀ ω : ℝ, |ω| ≤ ω₀ → ∀ u ∈ groundStateSet a b c a₂ b₂ c₂ ω F,
      |I₂ω b b₂ ω u| ≤ M ∧ |I₂ b b₂ u| ≤ M ∧ ‖u‖ ≤ M := by
  obtain ⟨C_S, hCS_pos, hCS⟩ := lemma_2_10_i hb hb₂ hF hF0 hp hFa hq₁ hq₁₂ hC hFb hFc
  have hω₀_abs : |ω₀| < omegaMax a b c a₂ b₂ c₂ := by rwa [abs_of_nonneg hω₀_nonneg]
  set M₁₀ := coercivityConstM1 a b c a₂ b₂ c₂ ω₀
  have hM₁₀_pos : 0 < M₁₀ := coercivityConstM1_pos hb hb₂ hω₀_abs
  set R₂ := (2 * (p + 2) / p) * C_S / M₁₀
  have hR₂_pos : 0 < R₂ := by positivity
  set C_b := max (1 : ℝ) (max |b| |b₂|)
  have hCb_ge : 1 ≤ C_b := le_max_left _ _
  set M := max (Real.sqrt R₂) (C_b * R₂)
  have hM_pos : 0 < M := lt_of_lt_of_le (mul_pos (by linarith) hR₂_pos) (le_max_right _ _)
  refine ⟨M, hM_pos, fun ω hω u hu ↦ ?_⟩
  have hω_lt : |ω| < omegaMax a b c a₂ b₂ c₂ := hω.trans_lt hω₀
  have hω_lt_one : |ω| < 1 := abs_lt_one_of_lt_omegaMax hω_lt
  have hω_le_abs : |ω| ≤ |ω₀| := by rwa [abs_of_nonneg hω₀_nonneg]
  have hM1_le : M₁₀ ≤ coercivityConstM1 a b c a₂ b₂ c₂ ω :=
    coercivityConstM1_anti_abs hb.le hb₂.le hω_le_abs
  obtain ⟨_, hJu, hPu⟩ := (mem_groundStateSet_iff _ _ _ _ _ _ _ _ _).mp hu
  have hS_le : Sω a b c a₂ b₂ c₂ ω F ≤ C_S := (hCS ω hω_lt).2
  have hJge := Jωp_ge_mul_Iω hF hF0 hp hFa hq₁ hq₁₂ hC hFb a b c a₂ b₂ c₂ ω u
  rw [Jωp_eq_Jω_of_Pω_eq_zero hPu, hJu] at hJge
  have hIω_le : Iω a b c a₂ b₂ c₂ ω u ≤ (2 * (p + 2) / p) * C_S := by
    have hp2 : 0 < p + 2 := by linarith
    have hmul : p / (2 * (p + 2)) * Iω a b c a₂ b₂ c₂ ω u ≤ C_S := hJge.trans hS_le
    have hfactor : 0 < 2 * (p + 2) / p := by positivity
    have h1 := mul_le_mul_of_nonneg_left hmul hfactor.le
    have hid : 2 * (p + 2) / p * (p / (2 * (p + 2)) * Iω a b c a₂ b₂ c₂ ω u) =
        Iω a b c a₂ b₂ c₂ ω u := by
      field_simp [hp.ne', hp2.ne']
    linarith
  have hcoerc : M₁₀ * ‖u‖ ^ 2 ≤ Iω a b c a₂ b₂ c₂ ω u :=
    (mul_le_mul_of_nonneg_right hM1_le (sq_nonneg ‖u‖)).trans (lemma_2_3_i hb hb₂ hω_lt u).2.1
  have hnorm_sq : ‖u‖ ^ 2 ≤ R₂ := (le_div_iff₀' hM₁₀_pos).mpr (hcoerc.trans hIω_le)
  have hnorm : ‖u‖ ≤ Real.sqrt R₂ :=
    Real.sqrt_sq (norm_nonneg u) ▸ Real.sqrt_le_sqrt hnorm_sq
  have hI2 : |I₂ b b₂ u| ≤ (1 / 2) * C_b * R₂ :=
    (abs_I₂_le_mul_norm_sq b b₂ u).trans
      (mul_le_mul_of_nonneg_left hnorm_sq (by positivity))
  have hI2_le_M : |I₂ b b₂ u| ≤ M :=
    (by nlinarith : |I₂ b b₂ u| ≤ C_b * R₂).trans (le_max_right _ _)
  have hI2ω_le_M : |I₂ω b b₂ ω u| ≤ M := by
    rw [I₂ω_def, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h1 : 2 * |ω| * |I₂ b b₂ u| ≤ 2 * 1 * ((1 / 2) * C_b * R₂) := by
      have hwa : 2 * |ω| ≤ 2 * 1 := by linarith
      exact mul_le_mul hwa hI2 (abs_nonneg _) (by positivity)
    exact (by linarith : 2 * |ω| * |I₂ b b₂ u| ≤ C_b * R₂).trans (le_max_right _ _)
  exact ⟨hI2ω_le_M, hI2_le_M, hnorm.trans (le_max_left _ _)⟩

/-- Repaired uniform bound on `|I_{2,ω}(u)|`, `|I₂(u)|`, and `‖u‖_X` for ground states `u ∈ G_ω`
over `[ω₁, ω₂] ⊂ (0, omegaMax)`. -/
theorem lemma_2_10_ii_repaired
    {a b c a₂ b₂ c₂ : ℝ} {F : R4 → ℝ} {p q₁ q₂ C : ℝ}
    (hb : 0 < b) (hb₂ : 0 < b₂)
    (hF : ContDiff ℝ 2 F) (hF0 : F 0 = 0) (hp : 0 < p)
    (hFa : ∀ w : R4, (p + 2) * radialDeriv F w ≤ radialDeriv (radialDeriv F) w)
    (hq₁ : 0 < q₁) (hq₁₂ : q₁ ≤ q₂) (hC : 0 < C)
    (hFb : ∀ w : R4, ‖fderiv ℝ (fderiv ℝ F) w‖ ≤ C * (‖w‖ ^ q₁ + ‖w‖ ^ q₂))
    (hFc : ∃ u : EnergySpace, 0 < K F u)
    {ω₁ ω₂ : ℝ} (hω₁ : 0 < ω₁) (hω₁₂ : ω₁ < ω₂) (hω₂ : ω₂ < omegaMax a b c a₂ b₂ c₂) :
    ∃ M > 0, ∀ ω ∈ Icc ω₁ ω₂, ∀ u ∈ groundStateSet a b c a₂ b₂ c₂ ω F,
      |I₂ω b b₂ ω u| ≤ M ∧ |I₂ b b₂ u| ≤ M ∧ ‖u‖ ≤ M := by
  obtain ⟨M, hM_pos, hM⟩ :=
    lemma_2_10_ii_abs_le hb hb₂ hF hF0 hp hFa hq₁ hq₁₂ hC hFb hFc (hω₁.trans hω₁₂).le hω₂
  refine ⟨M, hM_pos, fun ω hω u hu ↦ hM ω ?_ u hu⟩
  rw [abs_of_pos (lt_of_lt_of_le hω₁ hω.1)]
  exact hω.2

/-! ### Local Nehari Curve and Envelope Derivative of `S(ω)` -/

section EnvelopeDerivative

variable {a b c a₂ b₂ c₂ ω : ℝ} {F : R4 → ℝ} {p q₁ q₂ C : ℝ}

/-- Given a ground state `u ∈ G_ω` at an admissible wave speed `|ω| < omegaMax`, the implicit
function theorem produces a local `C¹` Nehari comparison function `g` with `g(ω) = S(ω)`,
`S(ω') ≤ g(ω')` near `ω`, and `g'(ω) = -I₂(u)`. -/
private lemma exists_envelope_upper_curve
    (hb : 0 < b) (hb₂ : 0 < b₂) (hω : |ω| < omegaMax a b c a₂ b₂ c₂)
    (hF : ContDiff ℝ 2 F) (hF0 : F 0 = 0) (hp : 0 < p)
    (hFa : ∀ w : R4, (p + 2) * radialDeriv F w ≤ radialDeriv (radialDeriv F) w)
    (hq₁ : 0 < q₁) (hq₁₂ : q₁ ≤ q₂) (hC : 0 < C)
    (hFb : ∀ w : R4, ‖fderiv ℝ (fderiv ℝ F) w‖ ≤ C * (‖w‖ ^ q₁ + ‖w‖ ^ q₂))
    {u : EnergySpace} (hu : u ∈ groundStateSet a b c a₂ b₂ c₂ ω F) :
    ∃ g : ℝ → ℝ, g ω = Sω a b c a₂ b₂ c₂ ω F ∧
      (∀ᶠ ω' in 𝓝 ω, Sω a b c a₂ b₂ c₂ ω' F ≤ g ω') ∧
      HasDerivAt g (-I₂ b b₂ u) ω := by
  obtain ⟨hu_ne, hJu, hPu⟩ := (mem_groundStateSet_iff _ _ _ _ _ _ _ _ _).mp hu
  let Φ : ℝ × ℝ → ℝ := fun q ↦ Pω a b c a₂ b₂ c₂ q.1 F (q.2 • u)
  have hΦ_eq : Φ = fun q : ℝ × ℝ ↦
      I₁ a c a₂ c₂ u * q.2 ^ 2 - 2 * I₂ b b₂ u * (q.1 * q.2 ^ 2) - N F (q.2 • u) := by
    ext q
    dsimp only [Φ]
    rw [Pω_def, Iω_smul, Iω_def, I₂ω_def]
    ring
  have hN_c1 : ContDiff ℝ 1 (N F) := contDiff_one_N hF hp hFa hq₁ hq₁₂ hC hFb
  have hK_c1 : ContDiff ℝ 1 (K F) := contDiff_one_K hF hp hFa hq₁ hq₁₂ hC hFb hF0
  have hΦ_c1 : ContDiff ℝ 1 Φ := by
    rw [hΦ_eq]
    have hq1 : ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ q.1) := contDiff_fst
    have hq2 : ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ q.2) := contDiff_snd
    exact ((contDiff_const.mul (hq2.pow 2)).sub
      (contDiff_const.mul (hq1.mul (hq2.pow 2)))).sub
      (hN_c1.comp (hq2.smul contDiff_const))
  let d₁ : ℝ := -2 * I₂ b b₂ u
  let d₂ : ℝ := fderiv ℝ (Pω a b c a₂ b₂ c₂ ω F) u u
  let L : ℝ × ℝ →L[ℝ] ℝ :=
    d₁ • ContinuousLinearMap.fst ℝ ℝ ℝ + d₂ • ContinuousLinearMap.snd ℝ ℝ ℝ
  have hΦ_fderiv : HasFDerivAt Φ L (ω, (1 : ℝ)) := by
    rw [hΦ_eq]
    have h1 : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) (ω, (1 : ℝ)) :=
      hasFDerivAt_fst
    have h2 : HasFDerivAt (fun q : ℝ × ℝ ↦ q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (ω, (1 : ℝ)) :=
      hasFDerivAt_snd
    have h2sq := h2.pow 2
    have hprod := h1.mul h2sq
    have hpoly := (h2sq.const_mul (I₁ a c a₂ c₂ u)).sub (hprod.const_mul (2 * I₂ b b₂ u))
    have hsmul : HasFDerivAt (fun q : ℝ × ℝ ↦ q.2 • u)
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight u) (ω, (1 : ℝ)) :=
      h2.smul_const u
    have hN_at : HasFDerivAt (N F) (fderiv ℝ (N F) ((1 : ℝ) • u)) ((1 : ℝ) • u) :=
      (hN_c1.differentiable one_ne_zero _).hasFDerivAt
    have hN_comp := hN_at.comp (ω, (1 : ℝ)) hsmul
    refine (hpoly.sub hN_comp).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun ⟨s, t⟩ ↦ ?_
    simp only [L, d₁, d₂, sub_apply, add_apply, smul_apply, smul_eq_mul, comp_apply,
      smulRight_apply, coe_fst', coe_snd', one_smul, map_smul, nsmul_eq_mul]
    rw [fderiv_Pω_apply_self hF hp hFa hq₁ hq₁₂ hC hFb a b c a₂ b₂ c₂ ω u, Iω_def, I₂ω_def]
    norm_num
    ring
  have hΦ_strict : HasStrictFDerivAt Φ L (ω, (1 : ℝ)) := by
    have hs := (hΦ_c1.contDiffAt (x := (ω, (1 : ℝ)))).hasStrictFDerivAt_fderiv one_ne_zero
    rwa [hΦ_fderiv.fderiv] at hs
  have hd₂_neg : d₂ < 0 :=
    (fderiv_Pω_apply_self_neg hb hb₂ hω hF hp hFa hq₁ hq₁₂ hC hFb hu_ne hPu).2
  have hL2 : L.comp (ContinuousLinearMap.inr ℝ ℝ ℝ) =
      (ContinuousLinearMap.id ℝ ℝ).smulRight d₂ := by
    ext1
    simp [L, smul_eq_mul]
  have hinv : (L.comp (ContinuousLinearMap.inr ℝ ℝ ℝ)).IsInvertible := by
    rw [hL2]
    let inv : ℝ →L[ℝ] ℝ := (ContinuousLinearMap.id ℝ ℝ).smulRight d₂⁻¹
    refine ContinuousLinearMap.IsInvertible.of_inverse (g := inv) ?_ ?_
    · ext1
      simp only [inv, comp_apply, smulRight_apply, id_apply, smul_eq_mul, one_mul]
      exact inv_mul_cancel₀ hd₂_neg.ne
    · ext1
      simp only [inv, comp_apply, smulRight_apply, id_apply, smul_eq_mul, one_mul]
      exact mul_inv_cancel₀ hd₂_neg.ne
  let α : ℝ → ℝ := hΦ_strict.implicitFunctionOfProdDomain hinv
  have hΦ_at : Φ (ω, 1) = 0 := by simp [Φ, hPu]
  have hα_eq : ∀ᶠ ω' in 𝓝 ω, Pω a b c a₂ b₂ c₂ ω' F (α ω' • u) = 0 := by
    filter_upwards [hΦ_strict.eventually_apply_implicitFunctionOfProdDomain hinv] with ω' hω'
    exact hω'.trans hΦ_at
  have hα_at : α ω = 1 := by
    have h0 :=
      (hΦ_strict.eventually_apply_eq_iff_implicitFunctionOfProdDomain hinv).self_of_nhds
    exact h0.mp rfl
  have hα_strict : HasStrictFDerivAt α
      (-(L.comp (ContinuousLinearMap.inr ℝ ℝ ℝ)).inverse ∘L
        (L.comp (ContinuousLinearMap.inl ℝ ℝ ℝ))) ω :=
    hΦ_strict.hasStrictFDerivAt_implicitFunctionOfProdDomain hinv
  let dα : ℝ := (-(L.comp (ContinuousLinearMap.inr ℝ ℝ ℝ)).inverse ∘L
    (L.comp (ContinuousLinearMap.inl ℝ ℝ ℝ))) 1
  have hα_deriv : HasDerivAt α dα ω := hα_strict.hasFDerivAt.hasDerivAt
  let g : ℝ → ℝ := fun ω' ↦ Jω a b c a₂ b₂ c₂ ω' F (α ω' • u)
  have hg_at : g ω = Sω a b c a₂ b₂ c₂ ω F := by
    simp only [g, hα_at, one_smul, hJu]
  have hω_ev : ∀ᶠ ω' in 𝓝 ω, |ω'| < omegaMax a b c a₂ b₂ c₂ :=
    continuous_abs.continuousAt.eventually (Iio_mem_nhds hω)
  have hα_pos_ev : ∀ᶠ ω' in 𝓝 ω, 0 < α ω' := by
    have h1 : Ioi (0 : ℝ) ∈ 𝓝 (α ω) := by
      rw [hα_at]
      exact Ioi_mem_nhds zero_lt_one
    exact hα_deriv.continuousAt.eventually h1
  have hg_ge : ∀ᶠ ω' in 𝓝 ω, Sω a b c a₂ b₂ c₂ ω' F ≤ g ω' := by
    filter_upwards [hω_ev, hα_pos_ev, hα_eq] with ω' hω' hα' hP'
    exact Sω_le_Jω_of_mem_constraintManifold hb hb₂ hω' hF hF0 hp hFa hq₁ hq₁₂ hC hFb
      (smul_ne_zero hα'.ne' hu_ne) hP'
  have hg_deriv : HasDerivAt g (-I₂ b b₂ u) ω := by
    have hg_eq : g = fun ω' : ℝ ↦
        (1 / 2) * I₁ a c a₂ c₂ u * (α ω') ^ 2 - I₂ b b₂ u * (ω' * (α ω') ^ 2) -
          K F (α ω' • u) := by
      ext ω'
      dsimp only [g]
      rw [Jω_def, Iω_smul, Iω_def, I₂ω_def]
      ring
    rw [hg_eq]
    have hα_sq : HasDerivAt (fun ω' ↦ (α ω') ^ 2) (((2 : ℕ) * (α ω) ^ (2 - 1)) * dα) ω :=
      hα_deriv.pow 2
    have hterm1 := hα_sq.const_mul ((1 / 2) * I₁ a c a₂ c₂ u)
    have hterm2 := ((hasDerivAt_id' ω).mul hα_sq).const_mul (I₂ b b₂ u)
    have hK_at : HasFDerivAt (K F) (fderiv ℝ (K F) (α ω • u)) (α ω • u) :=
      (hK_c1.differentiable one_ne_zero _).hasFDerivAt
    have hterm3 : HasDerivAt (fun ω' ↦ K F (α ω' • u)) (fderiv ℝ (K F) (α ω • u) (dα • u)) ω :=
      hK_at.comp_hasDerivAt ω (hα_deriv.smul_const u)
    refine ((hterm1.sub hterm2).sub hterm3).congr_deriv ?_
    rw [hα_at, one_smul, map_smul, smul_eq_mul,
      fderiv_K_apply_self hF hp hFa hq₁ hq₁₂ hC hFb hF0 u]
    have hPu' : I₁ a c a₂ c₂ u - 2 * ω * I₂ b b₂ u - N F u = 0 := by
      rw [Pω_def, Iω_def, I₂ω_def] at hPu
      linarith
    calc (1 / 2) * I₁ a c a₂ c₂ u * (↑2 * 1 ^ (2 - 1) * dα) -
          I₂ b b₂ u * (1 * 1 ^ 2 + ω * (↑2 * 1 ^ (2 - 1) * dα)) - dα * N F u
        = dα * (I₁ a c a₂ c₂ u - 2 * ω * I₂ b b₂ u - N F u) - I₂ b b₂ u := by
          norm_num; ring
      _ = -I₂ b b₂ u := by rw [hPu']; ring
  exact ⟨g, hg_at, hg_ge, hg_deriv⟩

/-- Sharp first-order upper envelope bound for the ground-state action `S(ω)`: for any
`u ∈ G_ω` and `ε > 0`, `S(ω') ≤ S(ω) - (ω' - ω) I₂(u) + ε |ω' - ω|` for all `ω'` sufficiently
close to `ω`. -/
theorem lemma_2_10_iii_envelope_upper
    (hb : 0 < b) (hb₂ : 0 < b₂) (hω : |ω| < omegaMax a b c a₂ b₂ c₂)
    (hF : ContDiff ℝ 2 F) (hF0 : F 0 = 0) (hp : 0 < p)
    (hFa : ∀ w : R4, (p + 2) * radialDeriv F w ≤ radialDeriv (radialDeriv F) w)
    (hq₁ : 0 < q₁) (hq₁₂ : q₁ ≤ q₂) (hC : 0 < C)
    (hFb : ∀ w : R4, ‖fderiv ℝ (fderiv ℝ F) w‖ ≤ C * (‖w‖ ^ q₁ + ‖w‖ ^ q₂))
    {u : EnergySpace} (hu : u ∈ groundStateSet a b c a₂ b₂ c₂ ω F) :
    ∀ ε > 0, ∀ᶠ ω' in 𝓝 ω,
      Sω a b c a₂ b₂ c₂ ω' F ≤
        Sω a b c a₂ b₂ c₂ ω F - (ω' - ω) * I₂ b b₂ u + ε * |ω' - ω| := by
  obtain ⟨g, hg_at, hg_ge, hg_deriv⟩ :=
    exists_envelope_upper_curve hb hb₂ hω hF hF0 hp hFa hq₁ hq₁₂ hC hFb hu
  intro ε hε
  have ho := (hasDerivAt_iff_isLittleO.mp hg_deriv).bound hε
  filter_upwards [hg_ge, ho] with ω' hS_le hbd
  rw [hg_at, Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul] at hbd
  have h1 := (le_abs_self _).trans hbd
  linarith

/-- Eventual lower bound on left difference quotients of `S` at `ω` for any `u ∈ G_ω`. -/
theorem lemma_2_10_iii_left_slope_lower
    (hb : 0 < b) (hb₂ : 0 < b₂) (hω : |ω| < omegaMax a b c a₂ b₂ c₂)
    (hF : ContDiff ℝ 2 F) (hF0 : F 0 = 0) (hp : 0 < p)
    (hFa : ∀ w : R4, (p + 2) * radialDeriv F w ≤ radialDeriv (radialDeriv F) w)
    (hq₁ : 0 < q₁) (hq₁₂ : q₁ ≤ q₂) (hC : 0 < C)
    (hFb : ∀ w : R4, ‖fderiv ℝ (fderiv ℝ F) w‖ ≤ C * (‖w‖ ^ q₁ + ‖w‖ ^ q₂))
    {u : EnergySpace} (hu : u ∈ groundStateSet a b c a₂ b₂ c₂ ω F) :
    ∀ ε > 0, ∀ᶠ ω' in 𝓝[<] ω,
      -I₂ b b₂ u - ε ≤
        (Sω a b c a₂ b₂ c₂ ω' F - Sω a b c a₂ b₂ c₂ ω F) / (ω' - ω) := by
  intro ε hε
  have hev := (lemma_2_10_iii_envelope_upper hb hb₂ hω hF hF0 hp hFa hq₁ hq₁₂ hC hFb hu ε hε)
    |>.filter_mono (nhdsWithin_le_nhds (s := Iio ω))
  filter_upwards [hev, self_mem_nhdsWithin] with ω' hle (hlt : ω' < ω)
  have hneg : ω' - ω < 0 := sub_neg.mpr hlt
  have habs : |ω' - ω| = -(ω' - ω) := abs_of_neg hneg
  rw [habs] at hle
  rw [le_div_iff_of_neg hneg]
  linarith

/-- Eventual upper bound on right difference quotients of `S` at `ω` for any `u ∈ G_ω`. -/
theorem lemma_2_10_iii_right_slope_upper
    (hb : 0 < b) (hb₂ : 0 < b₂) (hω : |ω| < omegaMax a b c a₂ b₂ c₂)
    (hF : ContDiff ℝ 2 F) (hF0 : F 0 = 0) (hp : 0 < p)
    (hFa : ∀ w : R4, (p + 2) * radialDeriv F w ≤ radialDeriv (radialDeriv F) w)
    (hq₁ : 0 < q₁) (hq₁₂ : q₁ ≤ q₂) (hC : 0 < C)
    (hFb : ∀ w : R4, ‖fderiv ℝ (fderiv ℝ F) w‖ ≤ C * (‖w‖ ^ q₁ + ‖w‖ ^ q₂))
    {u : EnergySpace} (hu : u ∈ groundStateSet a b c a₂ b₂ c₂ ω F) :
    ∀ ε > 0, ∀ᶠ ω' in 𝓝[>] ω,
      (Sω a b c a₂ b₂ c₂ ω' F - Sω a b c a₂ b₂ c₂ ω F) / (ω' - ω) ≤
        -I₂ b b₂ u + ε := by
  intro ε hε
  have hev := (lemma_2_10_iii_envelope_upper hb hb₂ hω hF hF0 hp hFa hq₁ hq₁₂ hC hFb hu ε hε)
    |>.filter_mono (nhdsWithin_le_nhds (s := Ioi ω))
  filter_upwards [hev, self_mem_nhdsWithin] with ω' hle (hgt : ω < ω')
  have hpos : 0 < ω' - ω := sub_pos.mpr hgt
  have habs : |ω' - ω| = ω' - ω := abs_of_pos hpos
  rw [habs] at hle
  rw [div_le_iff₀ hpos]
  linarith

/-- Any left derivative `d` of `S` at `ω` satisfies `-I₂(u) ≤ d` for every `u ∈ G_ω`. -/
theorem lemma_2_10_iii_hasDerivWithinAt_Iio_ge
    (hb : 0 < b) (hb₂ : 0 < b₂) (hω : |ω| < omegaMax a b c a₂ b₂ c₂)
    (hF : ContDiff ℝ 2 F) (hF0 : F 0 = 0) (hp : 0 < p)
    (hFa : ∀ w : R4, (p + 2) * radialDeriv F w ≤ radialDeriv (radialDeriv F) w)
    (hq₁ : 0 < q₁) (hq₁₂ : q₁ ≤ q₂) (hC : 0 < C)
    (hFb : ∀ w : R4, ‖fderiv ℝ (fderiv ℝ F) w‖ ≤ C * (‖w‖ ^ q₁ + ‖w‖ ^ q₂))
    {u : EnergySpace} (hu : u ∈ groundStateSet a b c a₂ b₂ c₂ ω F)
    {d : ℝ} (hd : HasDerivWithinAt (fun ω' ↦ Sω a b c a₂ b₂ c₂ ω' F) d (Iio ω) ω) :
    -I₂ b b₂ u ≤ d := by
  by_contra hlt
  push Not at hlt
  set ε := (-I₂ b b₂ u - d) / 3 with hε_def
  have hε : 0 < ε := by linarith
  have h1 := (lemma_2_10_iii_envelope_upper hb hb₂ hω hF hF0 hp hFa hq₁ hq₁₂ hC hFb hu ε hε)
    |>.filter_mono (nhdsWithin_le_nhds (s := Iio ω))
  have h2 := (hasDerivWithinAt_iff_isLittleO.mp hd).bound hε
  obtain ⟨ω', hle, hbd, hlt_ω⟩ := (h1.and (h2.and self_mem_nhdsWithin)).exists
  have hneg : ω' - ω < 0 := sub_neg.mpr hlt_ω
  have habs : |ω' - ω| = -(ω' - ω) := abs_of_neg hneg
  rw [Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul, habs] at hbd
  rw [habs] at hle
  have hlow := (neg_le_abs _).trans hbd
  nlinarith

/-- Any right derivative `d` of `S` at `ω` satisfies `d ≤ -I₂(u)` for every `u ∈ G_ω`. -/
theorem lemma_2_10_iii_hasDerivWithinAt_Ioi_le
    (hb : 0 < b) (hb₂ : 0 < b₂) (hω : |ω| < omegaMax a b c a₂ b₂ c₂)
    (hF : ContDiff ℝ 2 F) (hF0 : F 0 = 0) (hp : 0 < p)
    (hFa : ∀ w : R4, (p + 2) * radialDeriv F w ≤ radialDeriv (radialDeriv F) w)
    (hq₁ : 0 < q₁) (hq₁₂ : q₁ ≤ q₂) (hC : 0 < C)
    (hFb : ∀ w : R4, ‖fderiv ℝ (fderiv ℝ F) w‖ ≤ C * (‖w‖ ^ q₁ + ‖w‖ ^ q₂))
    {u : EnergySpace} (hu : u ∈ groundStateSet a b c a₂ b₂ c₂ ω F)
    {d : ℝ} (hd : HasDerivWithinAt (fun ω' ↦ Sω a b c a₂ b₂ c₂ ω' F) d (Ioi ω) ω) :
    d ≤ -I₂ b b₂ u := by
  by_contra hgt
  push Not at hgt
  set ε := (d + I₂ b b₂ u) / 3 with hε_def
  have hε : 0 < ε := by linarith
  have h1 := (lemma_2_10_iii_envelope_upper hb hb₂ hω hF hF0 hp hFa hq₁ hq₁₂ hC hFb hu ε hε)
    |>.filter_mono (nhdsWithin_le_nhds (s := Ioi ω))
  have h2 := (hasDerivWithinAt_iff_isLittleO.mp hd).bound hε
  obtain ⟨ω', hle, hbd, hgt_ω⟩ := (h1.and (h2.and self_mem_nhdsWithin)).exists
  have hpos : 0 < ω' - ω := sub_pos.mpr hgt_ω
  have habs : |ω' - ω| = ω' - ω := abs_of_pos hpos
  rw [Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul, habs] at hbd
  rw [habs] at hle
  have hlow := (neg_le_abs _).trans hbd
  nlinarith

/-- Sharp repaired derivative identity for the ground-state action: at every differentiability
point `ω` of `ω' ↦ S(ω')`, `HasDerivAt (fun ω' ↦ Sω ... ω' F) (-I₂ b b₂ u) ω` holds for every
ground state `u ∈ G_ω`. -/
theorem lemma_2_10_iii_hasDerivAt_of_differentiableAt
    (hb : 0 < b) (hb₂ : 0 < b₂) (hω : |ω| < omegaMax a b c a₂ b₂ c₂)
    (hF : ContDiff ℝ 2 F) (hF0 : F 0 = 0) (hp : 0 < p)
    (hFa : ∀ w : R4, (p + 2) * radialDeriv F w ≤ radialDeriv (radialDeriv F) w)
    (hq₁ : 0 < q₁) (hq₁₂ : q₁ ≤ q₂) (hC : 0 < C)
    (hFb : ∀ w : R4, ‖fderiv ℝ (fderiv ℝ F) w‖ ≤ C * (‖w‖ ^ q₁ + ‖w‖ ^ q₂))
    {u : EnergySpace} (hu : u ∈ groundStateSet a b c a₂ b₂ c₂ ω F)
    (hdiff : DifferentiableAt ℝ (fun ω' ↦ Sω a b c a₂ b₂ c₂ ω' F) ω) :
    HasDerivAt (fun ω' ↦ Sω a b c a₂ b₂ c₂ ω' F) (-I₂ b b₂ u) ω := by
  have hd := hdiff.hasDerivAt
  have hge := lemma_2_10_iii_hasDerivWithinAt_Iio_ge hb hb₂ hω hF hF0 hp hFa hq₁ hq₁₂ hC hFb hu
    (hd.hasDerivWithinAt (s := Iio ω))
  have hle := lemma_2_10_iii_hasDerivWithinAt_Ioi_le hb hb₂ hω hF hF0 hp hFa hq₁ hq₁₂ hC hFb hu
    (hd.hasDerivWithinAt (s := Ioi ω))
  have heq : deriv (fun ω' ↦ Sω a b c a₂ b₂ c₂ ω' F) ω = -I₂ b b₂ u := le_antisymm hle hge
  rwa [heq] at hd

/-- Derivative formula `S'(ω) = -I₂(u)` at every differentiability point `ω` of `S` for every
ground state `u ∈ G_ω`. -/
theorem lemma_2_10_iii_deriv_of_differentiableAt
    (hb : 0 < b) (hb₂ : 0 < b₂) (hω : |ω| < omegaMax a b c a₂ b₂ c₂)
    (hF : ContDiff ℝ 2 F) (hF0 : F 0 = 0) (hp : 0 < p)
    (hFa : ∀ w : R4, (p + 2) * radialDeriv F w ≤ radialDeriv (radialDeriv F) w)
    (hq₁ : 0 < q₁) (hq₁₂ : q₁ ≤ q₂) (hC : 0 < C)
    (hFb : ∀ w : R4, ‖fderiv ℝ (fderiv ℝ F) w‖ ≤ C * (‖w‖ ^ q₁ + ‖w‖ ^ q₂))
    {u : EnergySpace} (hu : u ∈ groundStateSet a b c a₂ b₂ c₂ ω F)
    (hdiff : DifferentiableAt ℝ (fun ω' ↦ Sω a b c a₂ b₂ c₂ ω' F) ω) :
    deriv (fun ω' ↦ Sω a b c a₂ b₂ c₂ ω' F) ω = -I₂ b b₂ u :=
  (lemma_2_10_iii_hasDerivAt_of_differentiableAt hb hb₂ hω hF hF0 hp hFa hq₁ hq₁₂ hC hFb hu
    hdiff).deriv

end EnvelopeDerivative

end Papers.arxiv_2502_15106
