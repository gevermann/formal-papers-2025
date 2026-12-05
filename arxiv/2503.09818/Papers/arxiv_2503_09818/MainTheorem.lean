module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Negar Mohammadnejad, "Positive singular
   solutions of a certain elliptic PDE", arXiv:2503.09818, https://arxiv.org/abs/2503.09818,
   DOI: https://doi.org/10.1016/j.jmaa.2025.130033. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_09818.LinearTheory
public import Papers.arxiv_2503_09818.NonlinearForcing

import Mathlib.Topology.MetricSpace.Contracting
import Papers.arxiv_2503_09818.RadialModel

/-!
# Contraction Fixed-Point Argument and Existence of Positive Singular Solutions

This module completes the nonlinear fixed-point analysis and proves the main existence, positivity,
blow-up, asymptotic decay, and infinite-multiplicity results for the singular elliptic gradient
system on the punctured unit ball `B_1 \ {0}` in `EuclideanSpace ℝ (Fin N)` when `3 ≤ N` and
`N / (N - 1) < p < 2`:

1. **Nonlinear fixed-point operator `nonlinearFixedPointMap` (`T_t`)**: defined on
   `CoupledC1Space N p` by composing the bounded linear coupled solver `linearSystemSolver N p t`
   with `(totalForcing N p t κ₁ z.ofLp.2, totalForcing N p t κ₂ z.ofLp.1)`. Any fixed point `z` of
   `T_t` yields a weak solution `(w_t + z.ofLp.1, w_t + z.ofLp.2)` of `solvesMainSystem N p κ₁ κ₂`.
2. **Ball-mapping ("into") and Lipschitz contraction estimates**: combining the `t`-independent
   operator bound on `linearSystemSolver` with the weighted `C⁰` forcing bounds in
   `NonlinearForcing` proves the coupled ball-mapping estimate
   (`exists_norm_nonlinearFixedPointMap_le`, `mapsTo_nonlinearFixedPointMap_contractionBall`) and
   the coupled Lipschitz difference estimate (`exists_norm_nonlinearFixedPointMap_sub_le`) on
   `contractionBall N p R`.
3. **Large-`t` Banach contraction and perturbation norm decay**: for continuous `κ₁, κ₂` on
   `overline(B_1)` vanishing at `0`, choosing a small reference radius `R_* > 0` makes `T_t` a
   `1 / 2`-contraction on `contractionBall N p R` for every `R ∈ (0, R_*]` and all sufficiently
   large `t ≥ T_R`. Uniqueness of fixed points in `contractionBall N p R_*` forces the canonical
   fixed point `z_t` to satisfy `‖z_t‖ → 0` as `t → ∞`.
4. **Main existence theorem (`exists_infinite_positive_singular_solutions`)**: for nonnegative
   continuous `κ₁, κ₂` with `κ₁ 0 = κ₂ 0 = 0`, the solutions `(u_t, v_t) = (w_t + φ_t, w_t + ψ_t)`
   are strictly positive on `B_1 \ {0}` (via the near-origin lower bound on `w_t` and the weak
   superharmonic barrier principle), blow up to `+∞` as `x → 0` (`x ≠ 0`), converge uniformly to
   `0` on `{x | ε ≤ ‖x‖ ≤ 1}` as `t → ∞` for every `ε > 0`, and form an infinite family of
   distinct positive singular solution pairs. An explicit three-dimensional anisotropic witness
   confirms joint satisfiability of all hypotheses.

## Main declarations

- `Papers.arxiv_2503_09818.nonlinearFixedPointMap`,
  `Papers.arxiv_2503_09818.solvesLinearSystem_nonlinearFixedPointMap`,
  `Papers.arxiv_2503_09818.solvesMainSystem_of_fixedPoint_nonlinearFixedPointMap`: the nonlinear
  fixed-point operator `T_t` and its bridge to `solvesMainSystem`.
- `Papers.arxiv_2503_09818.exists_norm_nonlinearFixedPointMap_le_xiParam`,
  `Papers.arxiv_2503_09818.exists_norm_nonlinearFixedPointMap_le`,
  `Papers.arxiv_2503_09818.mapsTo_nonlinearFixedPointMap_contractionBall`: coupled ball-mapping
  estimates on `contractionBall N p R`.
- `Papers.arxiv_2503_09818.exists_norm_nonlinearFixedPointMap_sub_le`: coupled Lipschitz
  estimate on `contractionBall N p R`.
- `Papers.arxiv_2503_09818.weighted_norm_gradient_radialModel_add_ge`: near-origin weighted
  gradient lower bound `‖x‖ ^ (σ + 1) * ‖∇(w_t + φ)(x)‖ ≥ ‖x‖ ^ (σ + 1) * ‖∇ w_t(x)‖ - R`.
- `Papers.arxiv_2503_09818.exists_positive_singular_solution_family_closedBall`,
  `Papers.arxiv_2503_09818.exists_infinite_positive_singular_solutions`,
  `Papers.arxiv_2503_09818.infinite_setOf_positive_singular_solutions`: existence of an infinite
  one-parameter family of positive singular solutions blowing up at `0` and converging uniformly to
  `0` away from `0` as `t → ∞`.
- `Papers.arxiv_2503_09818.nonvacuity_witness_dim3`: concrete non-radial three-dimensional
  intended-domain witness (`N = 3`, `p = 7 / 4`, anisotropic `κ₁, κ₂`).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2503.09818`):
- `\label{non-map1}`, `\label{non-map}`: `Papers.arxiv_2503_09818.nonlinearFixedPointMap`,
  `Papers.arxiv_2503_09818.solvesLinearSystem_nonlinearFixedPointMap`,
  `Papers.arxiv_2503_09818.solvesMainSystem_of_fixedPoint_nonlinearFixedPointMap`.
- Lemma 3.2:
  `Papers.arxiv_2503_09818.exists_norm_nonlinearFixedPointMap_le_xiParam`,
  `Papers.arxiv_2503_09818.exists_norm_nonlinearFixedPointMap_le`,
  `Papers.arxiv_2503_09818.mapsTo_nonlinearFixedPointMap_contractionBall`.
- Lemma 3.3:
  `Papers.arxiv_2503_09818.exists_norm_nonlinearFixedPointMap_sub_le`.
- Theorem 1.1 (`\label{main_theorem}`, `\label{eq_syst}` and Section 3.4):
  `Papers.arxiv_2503_09818.weighted_norm_gradient_radialModel_add_ge`,
  `Papers.arxiv_2503_09818.exists_positive_singular_solution_family_closedBall`,
  `Papers.arxiv_2503_09818.exists_infinite_positive_singular_solutions`,
  `Papers.arxiv_2503_09818.infinite_setOf_positive_singular_solutions`.

## Formalization Notes

None.
-/

public section

open Filter InnerProductSpace Metric Set Topology
open scoped ContDiff Gradient NNReal RealInnerProductSpace

namespace Papers.arxiv_2503_09818

private abbrev Euc (N : ℕ) := EuclideanSpace ℝ (Fin N)

/-! ### 1. Nonlinear Fixed-Point Operator `T_t` and Coupled Estimates -/

/-- Nonlinear fixed-point operator `T_t : CoupledC1Space N p → CoupledC1Space N p` mapping a pair
`z = (φ, ψ)` to `linearSystemSolver N p t (totalForcing N p t κ₁ ψ, totalForcing N p t κ₂ φ)`. -/
noncomputable def nonlinearFixedPointMap (N : ℕ) (p t : ℝ)
    (κ₁ κ₂ : EuclideanSpace ℝ (Fin N) → ℝ) (z : CoupledC1Space N p) : CoupledC1Space N p :=
  linearSystemSolver N p t (totalForcing N p t κ₁ z.ofLp.2, totalForcing N p t κ₂ z.ofLp.1)

/-- Definitional expansion of `nonlinearFixedPointMap`. -/
theorem nonlinearFixedPointMap_def (N : ℕ) (p t : ℝ)
    (κ₁ κ₂ : EuclideanSpace ℝ (Fin N) → ℝ) (z : CoupledC1Space N p) :
    nonlinearFixedPointMap N p t κ₁ κ₂ z =
      linearSystemSolver N p t
        (totalForcing N p t κ₁ z.ofLp.2, totalForcing N p t κ₂ z.ofLp.1) := by
  rfl

/-- For `3 ≤ N`, `N / (N - 1) < p < 2`, and `0 ≤ t`, the image components of
`nonlinearFixedPointMap N p t κ₁ κ₂ z` solve the coupled linearized system around
`radialModel N p t` with right-hand sides `totalForcing N p t κ₁ z.ofLp.2` and
`totalForcing N p t κ₂ z.ofLp.1`. -/
theorem solvesLinearSystem_nonlinearFixedPointMap {N : ℕ} {p t : ℝ}
    (hN : 3 ≤ N) (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p) (hp_hi : p < 2) (ht : 0 ≤ t)
    (κ₁ κ₂ : EuclideanSpace ℝ (Fin N) → ℝ) (z : CoupledC1Space N p) :
    solvesLinearSystem N p t
      (nonlinearFixedPointMap N p t κ₁ κ₂ z).ofLp.1
      (nonlinearFixedPointMap N p t κ₁ κ₂ z).ofLp.2
      (totalForcing N p t κ₁ z.ofLp.2) (totalForcing N p t κ₂ z.ofLp.1) :=
  solvesLinearSystem_linearSystemSolver hN hp_lo hp_hi ht
    (totalForcing N p t κ₁ z.ofLp.2) (totalForcing N p t κ₂ z.ofLp.1)

/-- Any fixed point `z` of `nonlinearFixedPointMap N p t κ₁ κ₂` produces a weak solution
`(radialModel N p t + z.ofLp.1, radialModel N p t + z.ofLp.2)` of `solvesMainSystem N p κ₁ κ₂`. -/
theorem solvesMainSystem_of_fixedPoint_nonlinearFixedPointMap {N : ℕ} {p t : ℝ}
    {κ₁ κ₂ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hN : 3 ≤ N) (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p) (hp_hi : p < 2) (ht : 0 ≤ t)
    (hκ₁ : ContinuousOn κ₁ (Metric.closedBall 0 1))
    (hκ₂ : ContinuousOn κ₂ (Metric.closedBall 0 1))
    {z : CoupledC1Space N p} (hfp : nonlinearFixedPointMap N p t κ₁ κ₂ z = z) :
    solvesMainSystem N p κ₁ κ₂
      (fun x ↦ radialModel N p t x + z.ofLp.1 x)
      (fun x ↦ radialModel N p t x + z.ofLp.2 x) := by
  have hlin := solvesLinearSystem_nonlinearFixedPointMap hN hp_lo hp_hi ht κ₁ κ₂ z
  rw [hfp] at hlin
  exact solvesMainSystem_of_solvesLinearSystem_totalForcing hN hp_lo hp_hi ht hκ₁ hκ₂ hlin

private lemma bddAbove_abs_ball {N : ℕ} {κ : Euc N → ℝ}
    (hκ : ContinuousOn κ (Metric.closedBall 0 1)) {δ : ℝ} (hδ1 : δ ≤ 1) :
    BddAbove ((fun x ↦ |κ x|) '' Metric.ball 0 δ) :=
  (((isCompact_closedBall (0 : Euc N) 1).image_of_continuousOn
    (continuous_abs.comp_continuousOn hκ)).bddAbove).mono
    (Set.image_mono (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall hδ1)))

private lemma bddAbove_abs_add_ball {N : ℕ} {κ₁ κ₂ : Euc N → ℝ}
    (hκ₁ : ContinuousOn κ₁ (Metric.closedBall 0 1))
    (hκ₂ : ContinuousOn κ₂ (Metric.closedBall 0 1)) {δ : ℝ} (hδ1 : δ ≤ 1) :
    BddAbove ((fun x ↦ |κ₁ x| + |κ₂ x|) '' Metric.ball 0 δ) :=
  (((isCompact_closedBall (0 : Euc N) 1).image_of_continuousOn
    ((continuous_abs.comp_continuousOn hκ₁).add
      (continuous_abs.comp_continuousOn hκ₂))).bddAbove).mono
    (Set.image_mono (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall hδ1)))

private lemma sSup_abs_add_nonneg {N : ℕ} {κ₁ κ₂ : Euc N → ℝ}
    (hκ₁ : ContinuousOn κ₁ (Metric.closedBall 0 1))
    (hκ₂ : ContinuousOn κ₂ (Metric.closedBall 0 1)) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    0 ≤ sSup ((fun x ↦ |κ₁ x| + |κ₂ x|) '' Metric.ball 0 δ) :=
  (add_nonneg (abs_nonneg (κ₁ 0)) (abs_nonneg (κ₂ 0))).trans
    (le_csSup (bddAbove_abs_add_ball hκ₁ hκ₂ hδ1) ⟨0, Metric.mem_ball_self hδ0, rfl⟩)

private lemma sSup_abs_fst_le_add {N : ℕ} {κ₁ κ₂ : Euc N → ℝ}
    (hκ₁ : ContinuousOn κ₁ (Metric.closedBall 0 1))
    (hκ₂ : ContinuousOn κ₂ (Metric.closedBall 0 1)) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    sSup ((fun x ↦ |κ₁ x|) '' Metric.ball 0 δ) ≤
      sSup ((fun x ↦ |κ₁ x| + |κ₂ x|) '' Metric.ball 0 δ) :=
  csSup_le ⟨|κ₁ 0|, 0, Metric.mem_ball_self hδ0, rfl⟩ <| by
    rintro _ ⟨x, hx, rfl⟩
    exact (le_add_of_nonneg_right (abs_nonneg (κ₂ x))).trans
      (le_csSup (bddAbove_abs_add_ball hκ₁ hκ₂ hδ1) ⟨x, hx, rfl⟩)

private lemma sSup_abs_snd_le_add {N : ℕ} {κ₁ κ₂ : Euc N → ℝ}
    (hκ₁ : ContinuousOn κ₁ (Metric.closedBall 0 1))
    (hκ₂ : ContinuousOn κ₂ (Metric.closedBall 0 1)) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    sSup ((fun x ↦ |κ₂ x|) '' Metric.ball 0 δ) ≤
      sSup ((fun x ↦ |κ₁ x| + |κ₂ x|) '' Metric.ball 0 δ) :=
  csSup_le ⟨|κ₂ 0|, 0, Metric.mem_ball_self hδ0, rfl⟩ <| by
    rintro _ ⟨x, hx, rfl⟩
    exact (le_add_of_nonneg_left (abs_nonneg (κ₁ x))).trans
      (le_csSup (bddAbove_abs_add_ball hκ₁ hκ₂ hδ1) ⟨x, hx, rfl⟩)

private lemma sSup_abs_add_le_add_sSup {N : ℕ} {κ₁ κ₂ : Euc N → ℝ}
    (hκ₁ : ContinuousOn κ₁ (Metric.closedBall 0 1))
    (hκ₂ : ContinuousOn κ₂ (Metric.closedBall 0 1)) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    sSup ((fun x ↦ |κ₁ x| + |κ₂ x|) '' Metric.ball 0 δ) ≤
      sSup ((fun x ↦ |κ₁ x|) '' Metric.ball 0 δ) +
        sSup ((fun x ↦ |κ₂ x|) '' Metric.ball 0 δ) :=
  csSup_le ⟨|κ₁ 0| + |κ₂ 0|, 0, Metric.mem_ball_self hδ0, rfl⟩ <| by
    rintro _ ⟨x, hx, rfl⟩
    exact add_le_add (le_csSup (bddAbove_abs_ball hκ₁ hδ1) ⟨x, hx, rfl⟩)
      (le_csSup (bddAbove_abs_ball hκ₂ hδ1) ⟨x, hx, rfl⟩)

private lemma tendsto_sSup_abs_add_ball_zero {N : ℕ} {κ₁ κ₂ : Euc N → ℝ}
    (hκ₁ : ContinuousOn κ₁ (Metric.closedBall 0 1))
    (hκ₂ : ContinuousOn κ₂ (Metric.closedBall 0 1))
    (hκ₁0 : κ₁ 0 = 0) (hκ₂0 : κ₂ 0 = 0) :
    Tendsto (fun δ ↦ sSup ((fun x ↦ |κ₁ x| + |κ₂ x|) '' Metric.ball 0 δ)) (𝓝[>] 0) (𝓝 0) := by
  have hsum : Tendsto (fun δ ↦ sSup ((fun x ↦ |κ₁ x|) '' Metric.ball 0 δ) +
      sSup ((fun x ↦ |κ₂ x|) '' Metric.ball 0 δ)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_sSup_abs_ball_zero hκ₁ hκ₁0).add (tendsto_sSup_abs_ball_zero hκ₂ hκ₂0)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with δ hδ
    exact sSup_abs_add_nonneg hκ₁ hκ₂ hδ.1 hδ.2.le
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with δ hδ
    exact sSup_abs_add_le_add_sSup hκ₁ hκ₂ hδ.1 hδ.2.le

/-- Weighted `CoupledC1Space` norm bound on `nonlinearFixedPointMap` over `contractionBall N p R`
with radial decay exponent `(xiParam N p - 1) * (p / (p - 1))`. -/
theorem exists_norm_nonlinearFixedPointMap_le_xiParam {N : ℕ} {p : ℝ}
    {κ₁ κ₂ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hN : 3 ≤ N) (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p) (hp_hi : p < 2)
    (hκ₁ : ContinuousOn κ₁ (Metric.closedBall 0 1))
    (hκ₂ : ContinuousOn κ₂ (Metric.closedBall 0 1)) :
    ∃ C > 0, ∀ R ∈ Set.Ioo (0 : ℝ) 1, ∀ δ ∈ Set.Ioo (0 : ℝ) 1, ∀ t > 1,
      ∀ z ∈ contractionBall N p R,
        ‖nonlinearFixedPointMap N p t κ₁ κ₂ z‖ ≤
          C * (R ^ p + sSup ((fun x ↦ |κ₁ x| + |κ₂ x|) '' Metric.ball 0 δ) +
            1 / (t ^ (p / (p - 1)) * δ ^ ((xiParam N p - 1) * (p / (p - 1))))) := by
  obtain ⟨C_lin, hC_lin, hlin⟩ := exists_norm_linearSystemSolver_le hN hp_lo hp_hi
  obtain ⟨C₁, hC₁, hf₁⟩ := exists_norm_totalForcing_le_xiParam hN hp_lo hp_hi hκ₁
  obtain ⟨C₂, hC₂, hf₂⟩ := exists_norm_totalForcing_le_xiParam hN hp_lo hp_hi hκ₂
  refine ⟨C_lin * (C₁ + C₂), by positivity, fun R hR δ hδ t ht z hz ↦ ?_⟩
  obtain ⟨hz₁, hz₂⟩ := mem_contractionBall_iff.mp hz
  have ht0 : 0 < t := zero_lt_one.trans ht
  have hb₁ := hf₁ R hR δ hδ t ht0 z.ofLp.2 hz₂
  have hb₂ := hf₂ R hR δ hδ t ht0 z.ofLp.1 hz₁
  have hS₁ := sSup_abs_fst_le_add hκ₁ hκ₂ hδ.1 hδ.2.le
  have hS₂ := sSup_abs_snd_le_add hκ₁ hκ₂ hδ.1 hδ.2.le
  set Sδ := sSup ((fun x ↦ |κ₁ x| + |κ₂ x|) '' Metric.ball 0 δ)
  set Tδ := 1 / (t ^ (p / (p - 1)) * δ ^ ((xiParam N p - 1) * (p / (p - 1))))
  have hb₁' : ‖totalForcing N p t κ₁ z.ofLp.2‖ ≤ C₁ * (R ^ p + Sδ + Tδ) :=
    hb₁.trans (mul_le_mul_of_nonneg_left (by linarith) hC₁.le)
  have hb₂' : ‖totalForcing N p t κ₂ z.ofLp.1‖ ≤ C₂ * (R ^ p + Sδ + Tδ) :=
    hb₂.trans (mul_le_mul_of_nonneg_left (by linarith) hC₂.le)
  calc ‖nonlinearFixedPointMap N p t κ₁ κ₂ z‖
      ≤ C_lin * ‖totalForcing N p t κ₁ z.ofLp.2‖ +
          C_lin * ‖totalForcing N p t κ₂ z.ofLp.1‖ := hlin ht0.le _ _
    _ ≤ C_lin * (C₁ * (R ^ p + Sδ + Tδ)) + C_lin * (C₂ * (R ^ p + Sδ + Tδ)) :=
          add_le_add (mul_le_mul_of_nonneg_left hb₁' hC_lin.le)
            (mul_le_mul_of_nonneg_left hb₂' hC_lin.le)
    _ = C_lin * (C₁ + C₂) * (R ^ p + Sδ + Tδ) := by ring

/-- Weighted `CoupledC1Space` norm bound on `nonlinearFixedPointMap` over `contractionBall N p R`
with dimensional exponent `(N - 1) * p - sigmaParam p - 2`. -/
theorem exists_norm_nonlinearFixedPointMap_le {N : ℕ} {p : ℝ}
    {κ₁ κ₂ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hN : 3 ≤ N) (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p) (hp_hi : p < 2)
    (hκ₁ : ContinuousOn κ₁ (Metric.closedBall 0 1))
    (hκ₂ : ContinuousOn κ₂ (Metric.closedBall 0 1)) :
    ∃ C > 0, ∀ R ∈ Set.Ioo (0 : ℝ) 1, ∀ δ ∈ Set.Ioo (0 : ℝ) 1, ∀ t > 1,
      ∀ z ∈ contractionBall N p R,
        ‖nonlinearFixedPointMap N p t κ₁ κ₂ z‖ ≤
          C * (R ^ p + sSup ((fun x ↦ |κ₁ x| + |κ₂ x|) '' Metric.ball 0 δ) +
            1 / (t ^ (p / (p - 1)) * δ ^ (((N : ℝ) - 1) * p - sigmaParam p - 2))) := by
  have hexp : ((N : ℝ) - 1) * p - sigmaParam p - 2 = (xiParam N p - 1) * (p / (p - 1)) := by
    rw [dim_sub_one_mul_p_sub_sigmaParam_sub_two (one_lt_p_of_div_lt hN hp_lo).ne', mul_div_assoc]
  simpa only [hexp] using exists_norm_nonlinearFixedPointMap_le_xiParam hN hp_lo hp_hi hκ₁ hκ₂

/-- Sufficient ball-mapping condition: if `nonlinearFixedPointMap N p t κ₁ κ₂` satisfies
`‖T_t z‖ ≤ R` for every `z ∈ contractionBall N p R`, then `T_t` maps `contractionBall N p R` into
itself. -/
theorem mapsTo_nonlinearFixedPointMap_contractionBall {N : ℕ} {p t R : ℝ}
    {κ₁ κ₂ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hb : ∀ z ∈ contractionBall N p R, ‖nonlinearFixedPointMap N p t κ₁ κ₂ z‖ ≤ R) :
    Set.MapsTo (nonlinearFixedPointMap N p t κ₁ κ₂)
      (contractionBall N p R) (contractionBall N p R) :=
  fun z hz ↦ mem_contractionBall_of_norm_le (hb z hz)

/-- Weighted `CoupledC1Space` Lipschitz difference bound on `nonlinearFixedPointMap` over
`contractionBall N p R` for `0 < R < 1`, `0 < δ < 1`, and `1 < t`. -/
theorem exists_norm_nonlinearFixedPointMap_sub_le {N : ℕ} {p : ℝ}
    {κ₁ κ₂ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hN : 3 ≤ N) (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p) (hp_hi : p < 2)
    (hκ₁ : ContinuousOn κ₁ (Metric.closedBall 0 1))
    (hκ₂ : ContinuousOn κ₂ (Metric.closedBall 0 1)) :
    ∃ C > 0, ∀ R ∈ Set.Ioo (0 : ℝ) 1, ∀ δ ∈ Set.Ioo (0 : ℝ) 1, ∀ t > 1,
      ∀ z₁ ∈ contractionBall N p R, ∀ z₂ ∈ contractionBall N p R,
        ‖nonlinearFixedPointMap N p t κ₁ κ₂ z₂ -
            nonlinearFixedPointMap N p t κ₁ κ₂ z₁‖ ≤
          C * (R ^ (p - 1) + sSup ((fun x ↦ |κ₁ x| + |κ₂ x|) '' Metric.ball 0 δ) +
            1 / (t * δ ^ (xiParam N p - 1))) * ‖z₂ - z₁‖ := by
  obtain ⟨C_lin, hC_lin, hlin⟩ := exists_norm_linearSystemSolver_le hN hp_lo hp_hi
  obtain ⟨C₁, hC₁, hf₁⟩ := exists_norm_totalForcing_sub_le_coupled hN hp_lo hp_hi hκ₁
  obtain ⟨C₂, hC₂, hf₂⟩ := exists_norm_totalForcing_sub_le_coupled hN hp_lo hp_hi hκ₂
  refine ⟨C_lin * (C₁ + C₂), by positivity, fun R hR δ hδ t ht z₁ hz₁ z₂ hz₂ ↦ ?_⟩
  have ht0 : 0 < t := zero_lt_one.trans ht
  have hb₁ := (hf₁ R hR δ hδ t ht0 z₁ hz₁ z₂ hz₂).1
  have hb₂ := (hf₂ R hR δ hδ t ht0 z₁ hz₁ z₂ hz₂).2
  have hS₁ := sSup_abs_fst_le_add hκ₁ hκ₂ hδ.1 hδ.2.le
  have hS₂ := sSup_abs_snd_le_add hκ₁ hκ₂ hδ.1 hδ.2.le
  set Sδ := sSup ((fun x ↦ |κ₁ x| + |κ₂ x|) '' Metric.ball 0 δ)
  set Uδ := 1 / (t * δ ^ (xiParam N p - 1))
  have hb₁' : ‖totalForcing N p t κ₁ z₂.ofLp.2 - totalForcing N p t κ₁ z₁.ofLp.2‖ ≤
      C₁ * (R ^ (p - 1) + Sδ + Uδ) * ‖z₂ - z₁‖ :=
    hb₁.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith) hC₁.le) (norm_nonneg _))
  have hb₂' : ‖totalForcing N p t κ₂ z₂.ofLp.1 - totalForcing N p t κ₂ z₁.ofLp.1‖ ≤
      C₂ * (R ^ (p - 1) + Sδ + Uδ) * ‖z₂ - z₁‖ :=
    hb₂.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith) hC₂.le) (norm_nonneg _))
  have hdiff_eq : nonlinearFixedPointMap N p t κ₁ κ₂ z₂ - nonlinearFixedPointMap N p t κ₁ κ₂ z₁ =
      linearSystemSolver N p t
        (totalForcing N p t κ₁ z₂.ofLp.2 - totalForcing N p t κ₁ z₁.ofLp.2,
          totalForcing N p t κ₂ z₂.ofLp.1 - totalForcing N p t κ₂ z₁.ofLp.1) := by
    rw [nonlinearFixedPointMap_def, nonlinearFixedPointMap_def, ← map_sub]
    rfl
  rw [hdiff_eq]
  calc ‖linearSystemSolver N p t
          (totalForcing N p t κ₁ z₂.ofLp.2 - totalForcing N p t κ₁ z₁.ofLp.2,
            totalForcing N p t κ₂ z₂.ofLp.1 - totalForcing N p t κ₂ z₁.ofLp.1)‖
      ≤ C_lin * ‖totalForcing N p t κ₁ z₂.ofLp.2 - totalForcing N p t κ₁ z₁.ofLp.2‖ +
          C_lin * ‖totalForcing N p t κ₂ z₂.ofLp.1 - totalForcing N p t κ₂ z₁.ofLp.1‖ :=
        hlin ht0.le _ _
    _ ≤ C_lin * (C₁ * (R ^ (p - 1) + Sδ + Uδ) * ‖z₂ - z₁‖) +
          C_lin * (C₂ * (R ^ (p - 1) + Sδ + Uδ) * ‖z₂ - z₁‖) :=
        add_le_add (mul_le_mul_of_nonneg_left hb₁' hC_lin.le)
          (mul_le_mul_of_nonneg_left hb₂' hC_lin.le)
    _ = C_lin * (C₁ + C₂) * (R ^ (p - 1) + Sδ + Uδ) * ‖z₂ - z₁‖ := by ring

/-! ### 2. Near-Origin Positivity, Origin Blow-Up, and Large-`t` Fixed-Point Decay -/

/-- Pointwise weighted gradient lower bound on `puncturedBall N 1` for `z ∈ contractionBall N p R`:
`‖x‖ ^ (σ + 1) * ‖∇ w_t(x)‖ - R ≤ ‖x‖ ^ (σ + 1) * ‖∇(w_t + φ)(x)‖`. -/
theorem weighted_norm_gradient_radialModel_add_ge {N : ℕ} {p t R : ℝ}
    (hN : 3 ≤ N) (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p) (ht : 0 ≤ t)
    {φ : WeightedC1ZeroSpace N p} (hφ : ‖φ‖ ≤ R)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ puncturedBall N 1) :
    ‖x‖ ^ (sigmaParam p + 1) * ‖∇ (radialModel N p t) x‖ - R ≤
      ‖x‖ ^ (sigmaParam p + 1) * ‖∇ (fun y ↦ radialModel N p t y + φ y) x‖ := by
  have hdw : DifferentiableAt ℝ (radialModel N p t) x :=
    (((contDiffOn_radialModel hN hp_lo ht).of_le one_le_two).differentiableOn
      one_ne_zero).differentiableAt ((isOpen_puncturedBall N 1).mem_nhds hx)
  have hdφ : DifferentiableAt ℝ (φ : Euc N → ℝ) x := φ.differentiableAt_of_mem_puncturedBall hx
  have hg_add : ∇ (fun y ↦ radialModel N p t y + φ y) x =
      ∇ (radialModel N p t) x + ∇ (φ : Euc N → ℝ) x := by
    change ∇ (radialModel N p t + (φ : Euc N → ℝ)) x = _
    simp [gradient, fderiv_add hdw hdφ]
  have htri : ‖∇ (radialModel N p t) x‖ - ‖∇ (φ : Euc N → ℝ) x‖ ≤
      ‖∇ (radialModel N p t) x + ∇ (φ : Euc N → ℝ) x‖ := by
    have h := norm_add_le (∇ (radialModel N p t) x + ∇ (φ : Euc N → ℝ) x) (-∇ (φ : Euc N → ℝ) x)
    simpa using h
  have hw_nn : 0 ≤ ‖x‖ ^ (sigmaParam p + 1) := Real.rpow_nonneg (norm_nonneg x) _
  have hmul := mul_le_mul_of_nonneg_left htri hw_nn
  have hφ_bd : ‖x‖ ^ (sigmaParam p + 1) * ‖∇ (φ : Euc N → ℝ) x‖ ≤ R :=
    (φ.weighted_grad_le_norm hx).trans hφ
  rw [hg_add]
  linarith

private noncomputable def originLowerConst (N : ℕ) (p : ℝ) : ℝ :=
  ((1 + betaParam N p) ^ (-(1 / (p - 1))) / sigmaParam p) * (1 - (1 / 2 : ℝ) ^ sigmaParam p)

private lemma originLowerConst_pos {N : ℕ} {p : ℝ}
    (hN : 3 ≤ N) (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p) (hp_hi : p < 2) :
    0 < originLowerConst N p := by
  have hp1 : 1 < p := one_lt_p_of_div_lt hN hp_lo
  have hσ : 0 < sigmaParam p := sigmaParam_pos hp1 hp_hi
  have hβ : 0 < betaParam N p := betaParam_pos hN hp_lo
  have hhalf : (1 / 2 : ℝ) ^ sigmaParam p < 1 := by
    calc (1 / 2 : ℝ) ^ sigmaParam p < (1 : ℝ) ^ sigmaParam p :=
          Real.rpow_lt_rpow (by norm_num) (by norm_num) hσ
      _ = 1 := Real.one_rpow _
  dsimp only [originLowerConst]
  exact mul_pos (div_pos (Real.rpow_pos_of_pos (by linarith) _) hσ) (sub_pos.mpr hhalf)

private lemma pos_near_origin_and_blowup_of_norm_le {N : ℕ} {p t : ℝ}
    (hN : 3 ≤ N) (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p) (hp_hi : p < 2) (ht : 0 ≤ t)
    {φ : WeightedC1ZeroSpace N p} (hφ : ‖φ‖ ≤ originLowerConst N p / 2) :
    (∃ ε ∈ Ioo (0 : ℝ) 1, ∀ x : Euc N, 0 < ‖x‖ → ‖x‖ ≤ ε →
      0 < radialModel N p t x + φ x) ∧
    Tendsto (fun x : Euc N ↦ radialModel N p t x + φ x) (𝓝[≠] 0) atTop := by
  have hp1 : 1 < p := one_lt_p_of_div_lt hN hp_lo
  have hσ : 0 < sigmaParam p := sigmaParam_pos hp1 hp_hi
  have hC₀ : 0 < originLowerConst N p := originLowerConst_pos hN hp_lo hp_hi
  obtain ⟨z, hz, hz_bd⟩ := exists_near_origin_lower_bound_radialModelProfile hN hp_lo hp_hi ht
  let ε : ℝ := z / 2
  have hε0 : 0 < ε := half_pos hz.1
  have hεz : ε < z := half_lt_self hz.1
  have hε1 : ε < 1 := hεz.trans hz.2
  have hlow : ∀ x : Euc N, 0 < ‖x‖ → ‖x‖ ≤ ε →
      (originLowerConst N p / 2) * (‖x‖⁻¹) ^ sigmaParam p ≤ radialModel N p t x + φ x := by
    intro x hx0 hxε
    have hxz : ‖x‖ < z := hxε.trans_lt hεz
    have hpb : x ∈ puncturedBall N 1 :=
      mem_puncturedBall_iff.mpr ⟨hxz.trans hz.2, norm_pos_iff.mp hx0⟩
    have hdiv_le : ‖x‖ / z ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hz.1 (by norm_num)]; dsimp only [ε] at hxε; linarith
    have hrpow_le : (‖x‖ / z) ^ sigmaParam p ≤ (1 / 2 : ℝ) ^ sigmaParam p :=
      Real.rpow_le_rpow (div_pos hx0 hz.1).le hdiv_le hσ.le
    have hc_pos : 0 < (1 + betaParam N p) ^ (-(1 / (p - 1))) / sigmaParam p :=
      div_pos (Real.rpow_pos_of_pos (by linarith [betaParam_pos hN hp_lo]) _) hσ
    have hw_lo : originLowerConst N p ≤ ‖x‖ ^ sigmaParam p * radialModel N p t x := by
      rw [radialModel_def]
      refine (mul_le_mul_of_nonneg_left (by linarith) hc_pos.le).trans (hz_bd ‖x‖ ⟨hx0, hxz⟩)
    have hφ_abs : ‖x‖ ^ sigmaParam p * |φ x| ≤ originLowerConst N p / 2 :=
      (φ.weighted_abs_le_norm hpb).trans hφ
    have hφ_lo : -(originLowerConst N p / 2) ≤ ‖x‖ ^ sigmaParam p * φ x := by
      have h1 : -|φ x| ≤ φ x := neg_abs_le (φ x)
      have h2 := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hx0.le (sigmaParam p))
      linarith
    have hsum_lo : originLowerConst N p / 2 ≤
        ‖x‖ ^ sigmaParam p * (radialModel N p t x + φ x) := by linarith
    have hr_pow : 0 < ‖x‖ ^ sigmaParam p := Real.rpow_pos_of_pos hx0 _
    rw [Real.inv_rpow hx0.le]
    calc (originLowerConst N p / 2) * (‖x‖ ^ sigmaParam p)⁻¹
        ≤ (‖x‖ ^ sigmaParam p * (radialModel N p t x + φ x)) * (‖x‖ ^ sigmaParam p)⁻¹ :=
          mul_le_mul_of_nonneg_right hsum_lo (inv_nonneg.mpr hr_pow.le)
      _ = radialModel N p t x + φ x := by
          rw [mul_comm (‖x‖ ^ sigmaParam p), mul_inv_cancel_right₀ hr_pow.ne']
  refine ⟨⟨ε, ⟨hε0, hε1⟩, fun x hx0 hxε ↦ ?_⟩, ?_⟩
  · exact (mul_pos (half_pos hC₀) (Real.rpow_pos_of_pos (inv_pos.mpr hx0) _)).trans_le
      (hlow x hx0 hxε)
  · have hnorm : Tendsto (fun x : Euc N ↦ ‖x‖) (𝓝[≠] 0) (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((continuous_norm.tendsto' 0 0 norm_zero).mono_left nhdsWithin_le_nhds)
        (eventually_mem_nhdsWithin.mono fun _ hx ↦ norm_pos_iff.mpr hx)
    have hinv : Tendsto (fun x : Euc N ↦ (originLowerConst N p / 2) * (‖x‖⁻¹) ^ sigmaParam p)
        (𝓝[≠] 0) atTop :=
      Tendsto.const_mul_atTop (half_pos hC₀)
        (((tendsto_rpow_atTop hσ).comp tendsto_inv_nhdsGT_zero).comp hnorm)
    refine tendsto_atTop_mono' _ ?_ hinv
    have hev_ball : ∀ᶠ x : Euc N in 𝓝[≠] 0, 0 < ‖x‖ ∧ ‖x‖ ≤ ε := by
      filter_upwards [eventually_mem_nhdsWithin,
        nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : Euc N) hε0)] with x hx0 hxb
      exact ⟨norm_pos_iff.mpr hx0, (mem_ball_zero_iff.mp hxb).le⟩
    exact hev_ball.mono fun x hx ↦ hlow x hx.1 hx.2

private lemma exists_unique_contraction_fixedPoint {N : ℕ} {p t R : ℝ}
    {κ₁ κ₂ : Euc N → ℝ} (hR : 0 ≤ R)
    (hmaps : Set.MapsTo (nonlinearFixedPointMap N p t κ₁ κ₂)
      (contractionBall N p R) (contractionBall N p R))
    (hlip : ∀ z₁ ∈ contractionBall N p R, ∀ z₂ ∈ contractionBall N p R,
      ‖nonlinearFixedPointMap N p t κ₁ κ₂ z₂ - nonlinearFixedPointMap N p t κ₁ κ₂ z₁‖ ≤
        (1 / 2 : ℝ) * ‖z₂ - z₁‖) :
    ∃! z : CoupledC1Space N p,
      z ∈ contractionBall N p R ∧ nonlinearFixedPointMap N p t κ₁ κ₂ z = z := by
  let S := contractionBall N p R
  have : Nonempty S := ⟨⟨0, zero_mem_contractionBall hR⟩⟩
  let F : S → S := hmaps.restrict _ _ _
  have hContract : ContractingWith (1 / 2 : ℝ≥0) F := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ ?_⟩
    rw [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat, Subtype.dist_eq, Subtype.dist_eq,
      dist_eq_norm, dist_eq_norm, norm_sub_rev (F w₁).1 (F w₂).1, norm_sub_rev w₁.1 w₂.1]
    exact hlip w₁.1 w₁.2 w₂.1 w₂.2
  let w₀ := hContract.fixedPoint F
  have hw₀ : F w₀ = w₀ := hContract.fixedPoint_isFixedPt
  refine ⟨w₀.1, ⟨w₀.2, congrArg Subtype.val hw₀⟩, fun z ⟨hz_mem, hz_fp⟩ ↦ ?_⟩
  have hsub_eq : (⟨z, hz_mem⟩ : S) = w₀ :=
    hContract.fixedPoint_unique (Subtype.ext hz_fp)
  exact congrArg Subtype.val hsub_eq

private lemma exists_contraction_schedule {N : ℕ} {p : ℝ} {κ₁ κ₂ : Euc N → ℝ}
    (hN : 3 ≤ N) (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p) (hp_hi : p < 2)
    (hκ₁ : ContinuousOn κ₁ (Metric.closedBall 0 1))
    (hκ₂ : ContinuousOn κ₂ (Metric.closedBall 0 1))
    (hκ₁0 : κ₁ 0 = 0) (hκ₂0 : κ₂ 0 = 0) :
    ∃ R₀ ∈ Ioo (0 : ℝ) 1, R₀ ≤ originLowerConst N p / 2 ∧
      ∀ R ∈ Ioc (0 : ℝ) R₀, ∃ T_R > 1, ∀ t ≥ T_R,
        ∃! z : CoupledC1Space N p,
          z ∈ contractionBall N p R ∧ nonlinearFixedPointMap N p t κ₁ κ₂ z = z := by
  have hp1 : 1 < p := one_lt_p_of_div_lt hN hp_lo
  have hp1_pos : 0 < p - 1 := sub_pos.mpr hp1
  have hC_orig : 0 < originLowerConst N p / 2 := half_pos (originLowerConst_pos hN hp_lo hp_hi)
  obtain ⟨C_into, hC_into, hinto⟩ :=
    exists_norm_nonlinearFixedPointMap_le_xiParam hN hp_lo hp_hi hκ₁ hκ₂
  obtain ⟨C_lip, hC_lip, hlip⟩ :=
    exists_norm_nonlinearFixedPointMap_sub_le hN hp_lo hp_hi hκ₁ hκ₂
  have hrpow0 : Tendsto (fun r : ℝ ↦ r ^ (p - 1)) (𝓝[>] 0) (𝓝 0) := by
    have hc := (Real.continuousAt_rpow_const 0 (p - 1) (Or.inr hp1_pos.le)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    rwa [Real.zero_rpow hp1_pos.ne'] at hc
  have hev_R₀ : ∀ᶠ r : ℝ in 𝓝[>] 0,
      r ∈ Ioo 0 (min 1 (originLowerConst N p / 2)) ∧
      r ^ (p - 1) < (1 / 3 : ℝ) / C_into ∧ r ^ (p - 1) < (1 / 6 : ℝ) / C_lip := by
    filter_upwards [Ioo_mem_nhdsGT (lt_min zero_lt_one hC_orig),
      hrpow0.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < (1 / 3 : ℝ) / C_into)),
      hrpow0.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < (1 / 6 : ℝ) / C_lip))]
      with r hr1 hr2 hr3
    exact ⟨hr1, hr2, hr3⟩
  obtain ⟨R₀, ⟨hR₀_pos, hR₀_min⟩, hR₀_into, hR₀_lip⟩ := hev_R₀.exists
  have hR₀_lt1 : R₀ < 1 := hR₀_min.trans_le (min_le_left _ _)
  have hR₀_orig : R₀ ≤ originLowerConst N p / 2 := hR₀_min.le.trans (min_le_right _ _)
  refine ⟨R₀, ⟨hR₀_pos, hR₀_lt1⟩, hR₀_orig, fun R ⟨hR_pos, hR_le⟩ ↦ ?_⟩
  have hR_Ioo : R ∈ Ioo (0 : ℝ) 1 := ⟨hR_pos, hR_le.trans_lt hR₀_lt1⟩
  have hRp1_le : R ^ (p - 1) ≤ R₀ ^ (p - 1) := Real.rpow_le_rpow hR_pos.le hR_le hp1_pos.le
  have hC_Rp : C_into * R ^ p ≤ R / 3 := by
    have hRp_eq : R ^ p = R ^ (p - 1) * R := by
      rw [← Real.rpow_add_one hR_pos.ne', sub_add_cancel]
    have h1 : C_into * R ^ (p - 1) ≤ 1 / 3 := by
      have hlt : C_into * R₀ ^ (p - 1) < 1 / 3 := by
        have := (lt_div_iff₀ hC_into).mp hR₀_into; linarith
      exact (mul_le_mul_of_nonneg_left hRp1_le hC_into.le).trans hlt.le
    rw [hRp_eq, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right h1 hR_pos.le).trans_eq (by ring)
  have hC_Rlip : C_lip * R ^ (p - 1) ≤ 1 / 6 := by
    have hlt : C_lip * R₀ ^ (p - 1) < 1 / 6 := by
      have := (lt_div_iff₀ hC_lip).mp hR₀_lip; linarith
    exact (mul_le_mul_of_nonneg_left hRp1_le hC_lip.le).trans hlt.le
  have hsSup_tend := tendsto_sSup_abs_add_ball_zero hκ₁ hκ₂ hκ₁0 hκ₂0
  have hev_δ : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ ∈ Ioo 0 1 ∧
      sSup ((fun x ↦ |κ₁ x| + |κ₂ x|) '' Metric.ball 0 δ) < (R / 3) / C_into ∧
      sSup ((fun x ↦ |κ₁ x| + |κ₂ x|) '' Metric.ball 0 δ) < (1 / 6 : ℝ) / C_lip := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one,
      hsSup_tend.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < (R / 3) / C_into)),
      hsSup_tend.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < (1 / 6 : ℝ) / C_lip))]
      with δ hδ1 hδ2 hδ3
    exact ⟨hδ1, hδ2, hδ3⟩
  obtain ⟨δ, hδ_Ioo, hδ_into, hδ_lip⟩ := hev_δ.exists
  set Sδ := sSup ((fun x ↦ |κ₁ x| + |κ₂ x|) '' Metric.ball 0 δ)
  have hC_Sinto : C_into * Sδ ≤ R / 3 := by
    have := (lt_div_iff₀ hC_into).mp hδ_into; linarith
  have hC_Slip : C_lip * Sδ ≤ 1 / 6 := by
    have := (lt_div_iff₀ hC_lip).mp hδ_lip; linarith
  let α : ℝ := p / (p - 1)
  have hα_pos : 0 < α := div_pos (zero_lt_one.trans hp1) hp1_pos
  let d₁ : ℝ := δ ^ ((xiParam N p - 1) * α)
  let d₂ : ℝ := δ ^ (xiParam N p - 1)
  have hd₁_pos : 0 < d₁ := Real.rpow_pos_of_pos hδ_Ioo.1 _
  have hd₂_pos : 0 < d₂ := Real.rpow_pos_of_pos hδ_Ioo.1 _
  have ht_into_tend : Tendsto (fun t : ℝ ↦ 1 / (t ^ α * d₁)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ ↦ d₁⁻¹ * t ^ (-α)) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop hα_pos).const_mul d₁⁻¹
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht0
    rw [Real.rpow_neg ht0.le, one_div, mul_inv, mul_comm]
  have ht_lip_tend : Tendsto (fun t : ℝ ↦ 1 / (t * d₂)) atTop (𝓝 0) := by
    simpa [one_div, mul_inv, mul_comm] using tendsto_inv_atTop_zero.const_mul d₂⁻¹
  have hev_t : ∀ᶠ t : ℝ in atTop, 2 ≤ t ∧
      1 / (t ^ α * d₁) < (R / 3) / C_into ∧ 1 / (t * d₂) < (1 / 6 : ℝ) / C_lip := by
    filter_upwards [eventually_ge_atTop (2 : ℝ),
      ht_into_tend.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < (R / 3) / C_into)),
      ht_lip_tend.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < (1 / 6 : ℝ) / C_lip))]
      with t ht1 ht2 ht3
    exact ⟨ht1, ht2, ht3⟩
  obtain ⟨T_R, hT_R⟩ := eventually_atTop.mp hev_t
  refine ⟨max T_R 2, by linarith [le_max_right T_R 2], fun t ht_ge ↦ ?_⟩
  obtain ⟨ht2, ht_into, ht_lip⟩ := hT_R t ((le_max_left T_R 2).trans ht_ge)
  have ht1 : 1 < t := by linarith
  have hC_Tinto : C_into * (1 / (t ^ α * d₁)) ≤ R / 3 := by
    have := (lt_div_iff₀ hC_into).mp ht_into; linarith
  have hC_Tlip : C_lip * (1 / (t * d₂)) ≤ 1 / 6 := by
    have := (lt_div_iff₀ hC_lip).mp ht_lip; linarith
  refine exists_unique_contraction_fixedPoint hR_pos.le
    (mapsTo_nonlinearFixedPointMap_contractionBall fun z hz ↦ ?_)
    (fun z₁ hz₁ z₂ hz₂ ↦ ?_)
  · exact (hinto R hR_Ioo δ hδ_Ioo t ht1 z hz).trans (by linarith)
  · refine (hlip R hR_Ioo δ hδ_Ioo t ht1 z₁ hz₁ z₂ hz₂).trans
      (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))

/-! ### 3. Main Theorem: Infinite Family of Positive Singular Solutions -/

private lemma tendstoUniformlyOn_perturbation_zero {N : ℕ} {p ε : ℝ} (hε : 0 < ε)
    {φ : ℝ → WeightedC1ZeroSpace N p} (hφ_tend : Tendsto (fun t ↦ ‖φ t‖) atTop (𝓝 0)) :
    TendstoUniformlyOn (fun t x ↦ φ t x) 0 atTop
      {x : Euc N | ε ≤ ‖x‖ ∧ ‖x‖ ≤ 1} := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro η hη
  by_cases hε1 : ε ≤ 1
  · have hc_pos : 0 < ε ^ sigmaParam p := Real.rpow_pos_of_pos hε _
    have hm_pos : 0 < min (ε ^ sigmaParam p) 1 := lt_min hc_pos zero_lt_one
    filter_upwards [hφ_tend.eventually
      (Iio_mem_nhds (mul_pos hm_pos hη))] with t ht x hx
    rw [Pi.zero_apply, dist_zero_left, Real.norm_eq_abs]
    have hx_ne : x ≠ 0 := norm_pos_iff.mp (hε.trans_le hx.1)
    have hx_pcb : x ∈ puncturedClosedBall N 1 := mem_puncturedClosedBall_iff.mpr ⟨hx.2, hx_ne⟩
    have hw_bd : ‖x‖ ^ sigmaParam p * |φ t x| ≤ ‖φ t‖ :=
      (φ t).weighted_abs_le_norm_of_mem_puncturedClosedBall hx_pcb
    have hm_le : min (ε ^ sigmaParam p) 1 ≤ ‖x‖ ^ sigmaParam p := by
      rcases le_total 0 (sigmaParam p) with hσ | hσ
      · exact (min_le_left _ _).trans (Real.rpow_le_rpow hε.le hx.1 hσ)
      · exact (min_le_right _ _).trans
          (by simpa using Real.rpow_le_rpow_of_nonpos (hε.trans_le hx.1) hx.2 hσ)
    have hmul : min (ε ^ sigmaParam p) 1 * |φ t x| ≤ ‖φ t‖ :=
      (mul_le_mul_of_nonneg_right hm_le (abs_nonneg _)).trans hw_bd
    exact lt_of_mul_lt_mul_left (hmul.trans_lt ht) hm_pos.le
  · refine Filter.Eventually.of_forall fun t x hx ↦ ?_
    exact False.elim (hε1 (hx.1.trans hx.2))

private lemma infinite_solution_pairs_of_pos_and_tendsto {N : ℕ} {T : ℝ}
    (hN : 3 ≤ N) {u v : ℝ → Euc N → ℝ}
    (hpos : ∀ t ≥ T, ∀ x ∈ puncturedBall N 1, 0 < u t x)
    (hunif : TendstoUniformlyOn u 0 atTop {x : Euc N | (1 / 2 : ℝ) ≤ ‖x‖ ∧ ‖x‖ ≤ 1}) :
    ((fun t ↦ (u t, v t)) '' Set.Ici T).Infinite := by
  let i₀ : Fin N := ⟨0, by omega⟩
  let x₀ : Euc N := (1 / 2 : ℝ) • EuclideanSpace.single i₀ (1 : ℝ)
  have hx₀_norm : ‖x₀‖ = 1 / 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num), PiLp.norm_single, norm_one, mul_one]
  have hx₀_pb : x₀ ∈ puncturedBall N 1 :=
    mem_puncturedBall_iff.mpr ⟨by linarith, norm_ne_zero_iff.mp (by linarith)⟩
  have hx₀_ann : x₀ ∈ {x : Euc N | (1 / 2 : ℝ) ≤ ‖x‖ ∧ ‖x‖ ≤ 1} :=
    ⟨by linarith, by linarith⟩
  have hpt_tend : Tendsto (fun t ↦ u t x₀) atTop (𝓝 0) :=
    hunif.tendsto_at hx₀_ann
  intro hfin
  let V : Set ℝ := (fun p : (Euc N → ℝ) × (Euc N → ℝ) ↦ p.1 x₀) ''
    ((fun t ↦ (u t, v t)) '' Set.Ici T)
  have hV_fin : V.Finite := hfin.image _
  have hV_ne : V.Nonempty := ⟨u T x₀, (u T, v T), ⟨T, le_rfl, rfl⟩, rfl⟩
  obtain ⟨m, hm_mem, hm_min⟩ := hV_fin.exists_minimalFor id V hV_ne
  rcases hm_mem with ⟨_, ⟨t₀, ht₀, rfl⟩, rfl⟩
  have hm_pos : 0 < u t₀ x₀ := hpos t₀ ht₀ x₀ hx₀_pb
  have hev : ∀ᶠ t : ℝ in atTop, T ≤ t ∧ u t x₀ < u t₀ x₀ := by
    filter_upwards [eventually_ge_atTop T,
      hpt_tend.eventually (Iio_mem_nhds hm_pos)] with t ht1 ht2
    exact ⟨ht1, ht2⟩
  obtain ⟨t₁, ht₁_ge, ht₁_lt⟩ := hev.exists
  have ht₁_mem : u t₁ x₀ ∈ V := ⟨(u t₁, v t₁), ⟨t₁, ht₁_ge, rfl⟩, rfl⟩
  have hmin_le : u t₀ x₀ ≤ u t₁ x₀ := hm_min ht₁_mem ht₁_lt.le
  exact ht₁_lt.not_ge hmin_le

/-- **Existence of an infinite family of positive singular solutions (closed-ball coefficients).**
Suppose `3 ≤ N`, `N / (N - 1) < p < 2`, and `κ₁, κ₂` are continuous and nonnegative on
`Metric.closedBall 0 1` with `κ₁ 0 = 0` and `κ₂ 0 = 0`. Then there exist `T > 1` and a
one-parameter family `(u t, v t)` (`t ≥ T`) of weak solutions to `solvesMainSystem N p κ₁ κ₂` on
`B_1 \ {0}` with zero boundary values on `∂B_1` such that:
1. `u t > 0` and `v t > 0` everywhere on `puncturedBall N 1` for every `t ≥ T`;
2. `u t x → +∞` and `v t x → +∞` as `x → 0` (`x ≠ 0`) for every `t ≥ T`;
3. `u t → 0` and `v t → 0` uniformly on `{x | ε ≤ ‖x‖ ∧ ‖x‖ ≤ 1}` as `t → +∞` for every `ε > 0`;
4. the solution set `{(u t, v t) | t ≥ T}` is infinite. -/
theorem exists_positive_singular_solution_family_closedBall {N : ℕ} {p : ℝ}
    {κ₁ κ₂ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hN : 3 ≤ N) (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p) (hp_hi : p < 2)
    (hκ₁_cont : ContinuousOn κ₁ (Metric.closedBall 0 1))
    (hκ₂_cont : ContinuousOn κ₂ (Metric.closedBall 0 1))
    (hκ₁_nonneg : ∀ x ∈ Metric.closedBall 0 1, 0 ≤ κ₁ x)
    (hκ₂_nonneg : ∀ x ∈ Metric.closedBall 0 1, 0 ≤ κ₂ x)
    (hκ₁_zero : κ₁ 0 = 0) (hκ₂_zero : κ₂ 0 = 0) :
    ∃ (T : ℝ) (u v : ℝ → EuclideanSpace ℝ (Fin N) → ℝ),
      1 < T ∧
      (∀ t ≥ T,
        solvesMainSystem N p κ₁ κ₂ (u t) (v t) ∧
        (∀ x ∈ puncturedBall N 1, 0 < u t x ∧ 0 < v t x) ∧
        Tendsto (u t) (𝓝[≠] 0) atTop ∧
        Tendsto (v t) (𝓝[≠] 0) atTop) ∧
      (∀ ε > 0,
        TendstoUniformlyOn u 0 atTop
          {x : EuclideanSpace ℝ (Fin N) | ε ≤ ‖x‖ ∧ ‖x‖ ≤ 1} ∧
        TendstoUniformlyOn v 0 atTop
          {x : EuclideanSpace ℝ (Fin N) | ε ≤ ‖x‖ ∧ ‖x‖ ≤ 1}) ∧
      ((fun t ↦ (u t, v t)) '' Set.Ici T).Infinite := by
  classical
  obtain ⟨R₀, hR₀_Ioo, hR₀_orig, hsched⟩ :=
    exists_contraction_schedule hN hp_lo hp_hi hκ₁_cont hκ₂_cont hκ₁_zero hκ₂_zero
  obtain ⟨T₀, hT₀_gt1, hT₀_uniq⟩ := hsched R₀ ⟨hR₀_Ioo.1, le_rfl⟩
  let zFam : ℝ → CoupledC1Space N p := fun t ↦
    if ht : T₀ ≤ t then (hT₀_uniq t ht).choose else 0
  have hzFam_eq : ∀ {t : ℝ} (ht : T₀ ≤ t), zFam t = (hT₀_uniq t ht).choose := fun {t} ht ↦ by
    dsimp only [zFam]; rw [dite_eq_left_of_eq_true (eq_true ht)]
  have hzFam_spec : ∀ {t : ℝ}, T₀ ≤ t →
      zFam t ∈ contractionBall N p R₀ ∧
      nonlinearFixedPointMap N p t κ₁ κ₂ (zFam t) = zFam t := by
    intro t ht
    rw [hzFam_eq ht]
    exact (hT₀_uniq t ht).choose_spec.1
  have hzFam_tend : Tendsto (fun t ↦ ‖zFam t‖) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro η hη
    let R := min (η / 3) R₀
    have hR_pos : 0 < R := lt_min (by positivity) hR₀_Ioo.1
    obtain ⟨T_R, _, hTR_uniq⟩ := hsched R ⟨hR_pos, min_le_right _ _⟩
    filter_upwards [eventually_ge_atTop (max T₀ T_R)] with t ht
    have ht₀ : T₀ ≤ t := (le_max_left T₀ T_R).trans ht
    have htR : T_R ≤ t := (le_max_right T₀ T_R).trans ht
    obtain ⟨z_R, ⟨hzR_mem, hzR_fp⟩, _⟩ := hTR_uniq t htR
    have hzR_in_R₀ : z_R ∈ contractionBall N p R₀ := by
      obtain ⟨h1, h2⟩ := mem_contractionBall_iff.mp hzR_mem
      exact mem_contractionBall_iff.mpr
        ⟨h1.trans (min_le_right _ _), h2.trans (min_le_right _ _)⟩
    have hz_eq : z_R = zFam t := by
      rw [hzFam_eq ht₀]
      exact (hT₀_uniq t ht₀).choose_spec.2 z_R ⟨hzR_in_R₀, hzR_fp⟩
    obtain ⟨h1, h2⟩ := mem_contractionBall_iff.mp (hz_eq ▸ hzR_mem)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), norm_coupledC1Space]
    have hR_eta : R ≤ η / 3 := min_le_left _ _
    linarith
  have hφ_tend : Tendsto (fun t ↦ ‖(zFam t).ofLp.1‖) atTop (𝓝 0) :=
    squeeze_zero (fun t ↦ norm_nonneg _)
      (fun t ↦ by rw [norm_coupledC1Space]; linarith [norm_nonneg (zFam t).ofLp.2]) hzFam_tend
  have hψ_tend : Tendsto (fun t ↦ ‖(zFam t).ofLp.2‖) atTop (𝓝 0) :=
    squeeze_zero (fun t ↦ norm_nonneg _)
      (fun t ↦ by rw [norm_coupledC1Space]; linarith [norm_nonneg (zFam t).ofLp.1]) hzFam_tend
  let u : ℝ → Euc N → ℝ := fun t x ↦ radialModel N p t x + (zFam t).ofLp.1 x
  let v : ℝ → Euc N → ℝ := fun t x ↦ radialModel N p t x + (zFam t).ofLp.2 x
  have hunif : ∀ ε > 0,
      TendstoUniformlyOn u 0 atTop {x : Euc N | ε ≤ ‖x‖ ∧ ‖x‖ ≤ 1} ∧
      TendstoUniformlyOn v 0 atTop {x : Euc N | ε ≤ ‖x‖ ∧ ‖x‖ ≤ 1} := by
    intro ε hε
    have hw_unif := tendstoUniformlyOn_radialModel_zero hN hp_lo hε
    have hφ_unif := tendstoUniformlyOn_perturbation_zero hε hφ_tend
    have hψ_unif := tendstoUniformlyOn_perturbation_zero hε hψ_tend
    refine ⟨?_, ?_⟩
    · refine (hw_unif.add hφ_unif).congr_right fun x _ ↦ ?_
      simp
    · refine (hw_unif.add hψ_unif).congr_right fun x _ ↦ ?_
      simp
  have hmain_props : ∀ t ≥ T₀,
      solvesMainSystem N p κ₁ κ₂ (u t) (v t) ∧
      (∀ x ∈ puncturedBall N 1, 0 < u t x ∧ 0 < v t x) ∧
      Tendsto (u t) (𝓝[≠] 0) atTop ∧
      Tendsto (v t) (𝓝[≠] 0) atTop := by
    intro t ht
    have ht_pos : 0 ≤ t := (zero_lt_one.trans hT₀_gt1).le.trans ht
    obtain ⟨hz_ball, hz_fp⟩ := hzFam_spec ht
    obtain ⟨hφ_R₀, hψ_R₀⟩ := mem_contractionBall_iff.mp hz_ball
    have hsol : solvesMainSystem N p κ₁ κ₂ (u t) (v t) :=
      solvesMainSystem_of_fixedPoint_nonlinearFixedPointMap hN hp_lo hp_hi ht_pos
        hκ₁_cont hκ₂_cont hz_fp
    obtain ⟨hu_eq, hv_eq, hu_cont, hv_cont, hu_bdry, hv_bdry⟩ :=
      (solvesMainSystem_def N p κ₁ κ₂ (u t) (v t)).mp hsol
    obtain ⟨⟨εu, ⟨hεu0, hεu1⟩, hu_in⟩, hu_blow⟩ :=
      pos_near_origin_and_blowup_of_norm_le hN hp_lo hp_hi ht_pos (hφ_R₀.trans hR₀_orig)
    obtain ⟨⟨εv, ⟨hεv0, hεv1⟩, hv_in⟩, hv_blow⟩ :=
      pos_near_origin_and_blowup_of_norm_le hN hp_lo hp_hi ht_pos (hψ_R₀.trans hR₀_orig)
    have hcb_sub : ∀ {x : Euc N}, x ∈ puncturedBall N 1 → x ∈ Metric.closedBall 0 1 :=
      fun hx ↦ Metric.mem_closedBall.mpr (by simpa using (mem_puncturedBall_iff.mp hx).1.le)
    have hu_pos : ∀ x ∈ puncturedBall N 1, 0 < u t x :=
      pos_on_puncturedBall_of_weak_superharmonic hN hεu0 hεu1 hu_eq
        (fun x hx ↦ mul_nonneg (by linarith [hκ₁_nonneg x (hcb_sub hx)])
          (Real.rpow_nonneg (norm_nonneg _) p))
        hu_cont hu_bdry hu_in
    have hv_pos : ∀ x ∈ puncturedBall N 1, 0 < v t x :=
      pos_on_puncturedBall_of_weak_superharmonic hN hεv0 hεv1 hv_eq
        (fun x hx ↦ mul_nonneg (by linarith [hκ₂_nonneg x (hcb_sub hx)])
          (Real.rpow_nonneg (norm_nonneg _) p))
        hv_cont hv_bdry hv_in
    exact ⟨hsol, fun x hx ↦ ⟨hu_pos x hx, hv_pos x hx⟩, hu_blow, hv_blow⟩
  refine ⟨T₀, u, v, hT₀_gt1, hmain_props, hunif, ?_⟩
  exact infinite_solution_pairs_of_pos_and_tendsto hN
    (fun t ht x hx ↦ ((hmain_props t ht).2.1 x hx).1) (hunif (1 / 2) (by norm_num)).1

/-- **Existence of an infinite family of positive singular solutions.**
Suppose `3 ≤ N`, `N / (N - 1) < p < 2`, and `κ₁, κ₂ : EuclideanSpace ℝ (Fin N) → ℝ` are continuous
nonnegative functions satisfying `κ₁ 0 = 0` and `κ₂ 0 = 0`. Then there exist `T > 1` and a
one-parameter family `(u t, v t)` (`t ≥ T`) of positive singular solutions to
`solvesMainSystem N p κ₁ κ₂` on `B_1 \ {0}` vanishing on `∂B_1` that blow up at the origin as
`x → 0` (`x ≠ 0`), converge uniformly to `0` on `{x | ε ≤ ‖x‖ ∧ ‖x‖ ≤ 1}` as `t → +∞` for every
`ε > 0`, and realize infinitely many distinct solution pairs. -/
theorem exists_infinite_positive_singular_solutions {N : ℕ} {p : ℝ}
    {κ₁ κ₂ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hN : 3 ≤ N) (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p) (hp_hi : p < 2)
    (hκ₁_cont : Continuous κ₁) (hκ₂_cont : Continuous κ₂)
    (hκ₁_nonneg : ∀ x, 0 ≤ κ₁ x) (hκ₂_nonneg : ∀ x, 0 ≤ κ₂ x)
    (hκ₁_zero : κ₁ 0 = 0) (hκ₂_zero : κ₂ 0 = 0) :
    ∃ (T : ℝ) (u v : ℝ → EuclideanSpace ℝ (Fin N) → ℝ),
      1 < T ∧
      (∀ t ≥ T,
        solvesMainSystem N p κ₁ κ₂ (u t) (v t) ∧
        (∀ x ∈ puncturedBall N 1, 0 < u t x ∧ 0 < v t x) ∧
        Tendsto (u t) (𝓝[≠] 0) atTop ∧
        Tendsto (v t) (𝓝[≠] 0) atTop) ∧
      (∀ ε > 0,
        TendstoUniformlyOn u 0 atTop
          {x : EuclideanSpace ℝ (Fin N) | ε ≤ ‖x‖ ∧ ‖x‖ ≤ 1} ∧
        TendstoUniformlyOn v 0 atTop
          {x : EuclideanSpace ℝ (Fin N) | ε ≤ ‖x‖ ∧ ‖x‖ ≤ 1}) ∧
      ((fun t ↦ (u t, v t)) '' Set.Ici T).Infinite :=
  exists_positive_singular_solution_family_closedBall hN hp_lo hp_hi
    hκ₁_cont.continuousOn hκ₂_cont.continuousOn
    (fun x _ ↦ hκ₁_nonneg x) (fun x _ ↦ hκ₂_nonneg x) hκ₁_zero hκ₂_zero

/-- Under the hypotheses of `exists_infinite_positive_singular_solutions`, the set of positive
singular solution pairs `(u, v)` of `solvesMainSystem N p κ₁ κ₂` blowing up at the origin is
infinite. -/
theorem infinite_setOf_positive_singular_solutions {N : ℕ} {p : ℝ}
    {κ₁ κ₂ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hN : 3 ≤ N) (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p) (hp_hi : p < 2)
    (hκ₁_cont : Continuous κ₁) (hκ₂_cont : Continuous κ₂)
    (hκ₁_nonneg : ∀ x, 0 ≤ κ₁ x) (hκ₂_nonneg : ∀ x, 0 ≤ κ₂ x)
    (hκ₁_zero : κ₁ 0 = 0) (hκ₂_zero : κ₂ 0 = 0) :
    {w : (EuclideanSpace ℝ (Fin N) → ℝ) × (EuclideanSpace ℝ (Fin N) → ℝ) |
      solvesMainSystem N p κ₁ κ₂ w.1 w.2 ∧
      (∀ x ∈ puncturedBall N 1, 0 < w.1 x ∧ 0 < w.2 x) ∧
      Tendsto w.1 (𝓝[≠] 0) atTop ∧ Tendsto w.2 (𝓝[≠] 0) atTop}.Infinite := by
  obtain ⟨T, u, v, _, hsol, _, hinf⟩ := exists_infinite_positive_singular_solutions
    hN hp_lo hp_hi hκ₁_cont hκ₂_cont hκ₁_nonneg hκ₂_nonneg hκ₁_zero hκ₂_zero
  refine hinf.mono ?_
  rintro _ ⟨t, ht, rfl⟩
  exact hsol t ht

/-! ### 4. Concrete Non-Radial Intended-Domain Non-Vacuity Witness (`N = 3`, `p = 7 / 4`) -/

/-- Concrete anisotropic intended-domain instantiation in dimension `N = 3` with exponent
`p = 7 / 4 ∈ (3 / 2, 2)` and non-radial coefficients `κ₁(x) = ‖x‖ ^ 2 + (x 0) ^ 2` and
`κ₂(x) = 2 * ‖x‖ ^ 2 + (x 1) ^ 4`, producing an infinite family of positive singular solutions. -/
theorem nonvacuity_witness_dim3 :
    let κ₁ : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ ‖x‖ ^ 2 + (x 0) ^ 2
    let κ₂ : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ 2 * ‖x‖ ^ 2 + (x 1) ^ 4
    ∃ (T : ℝ) (u v : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ),
      1 < T ∧
      (∀ t ≥ T,
        solvesMainSystem 3 (7 / 4) κ₁ κ₂ (u t) (v t) ∧
        (∀ x ∈ puncturedBall 3 1, 0 < u t x ∧ 0 < v t x) ∧
        Tendsto (u t) (𝓝[≠] 0) atTop ∧
        Tendsto (v t) (𝓝[≠] 0) atTop) ∧
      (∀ ε > 0,
        TendstoUniformlyOn u 0 atTop
          {x : EuclideanSpace ℝ (Fin 3) | ε ≤ ‖x‖ ∧ ‖x‖ ≤ 1} ∧
        TendstoUniformlyOn v 0 atTop
          {x : EuclideanSpace ℝ (Fin 3) | ε ≤ ‖x‖ ∧ ‖x‖ ≤ 1}) ∧
      ((fun t ↦ (u t, v t)) '' Set.Ici T).Infinite := by
  have hκ₁_cont : Continuous (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖x‖ ^ 2 + (x 0) ^ 2) :=
    (continuous_norm.pow 2).add ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 0).pow 2)
  have hκ₂_cont : Continuous (fun x : EuclideanSpace ℝ (Fin 3) ↦ 2 * ‖x‖ ^ 2 + (x 1) ^ 4) :=
    (continuous_const.mul (continuous_norm.pow 2)).add
      ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 1).pow 4)
  exact exists_infinite_positive_singular_solutions
    (by decide) (by norm_num) (by norm_num) hκ₁_cont hκ₂_cont
    (fun x ↦ by positivity) (fun x ↦ by positivity) (by simp) (by simp)

end Papers.arxiv_2503_09818
