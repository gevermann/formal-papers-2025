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

public import Papers.arxiv_2503_09818.FunctionSpaces

import Papers.arxiv_2503_09818.PowerInequalities
import Papers.arxiv_2503_09818.RadialModel

/-!
# Nonlinear Forcing Operators, Weighted Contraction Estimates, and Fixed-Point Bridge

This module defines the nonlinear gradient-power remainder forcing `I_t(ζ)`, coefficient
perturbation forcing `κ |∇ w_t + ∇ ζ|^p`, and combined forcing `H_i(ζ)` as bundled maps from
`WeightedC1ZeroSpace N p` into `WeightedC0Space N p` around `w_t = radialModel N p t`. It proves
the weighted `C⁰` ball-mapping and Lipschitz difference bounds together with the small-ball
supremum limit as `δ → 0⁺`, and shows that any fixed point of the coupled linearized system with
total forcing yields a weak solution `(w_t + φ, w_t + ψ)` of `solvesMainSystem`.

## Main declarations

- `remainderForcingFun`, `perturbationForcingFun`, `remainderForcing`, `perturbationForcing`,
  `totalForcing`: pointwise and bundled nonlinear forcing operators into `WeightedC0Space N p`.
- `tendsto_sSup_abs_ball_zero`: small-ball supremum convergence `sup_{B_δ} |κ| → 0` as `δ → 0⁺`
  for continuous `κ` on `overline(B_1)` with `κ 0 = 0`.
- `norm_remainderForcing_le`, `norm_remainderForcing_le_of_norm_le`,
  `exists_norm_remainderForcing_le`, `exists_norm_perturbationForcing_le`,
  `exists_norm_perturbationForcing_le_xiParam`, `exists_norm_totalForcing_le`,
  `exists_norm_totalForcing_le_xiParam`: weighted `C⁰` norm bounds.
- `norm_remainderForcing_sub_le`, `norm_remainderForcing_sub_le_of_norm_le`,
  `exists_norm_remainderForcing_sub_le`, `exists_norm_remainderForcing_sub_le_coupled`,
  `exists_norm_perturbationForcing_sub_le`, `exists_norm_perturbationForcing_sub_le_coupled`,
  `exists_norm_totalForcing_sub_le`, `exists_norm_totalForcing_sub_le_coupled`: weighted `C⁰`
  Lipschitz bounds on `WeightedC1ZeroSpace N p` and `CoupledC1Space N p`.
- `solvesMainSystem_of_solvesLinearSystem_totalForcing`: bridge from a coupled linearized
  solution forced by `totalForcing` to `solvesMainSystem`.

## Source correspondence

Corresponds to `main.tex`:
- `\label{eq_phi_psi}`, `\label{non-map}`: `remainderForcingFun`,
  `perturbationForcingFun`, `remainderForcing`, `perturbationForcing`, `totalForcing`,
  `solvesMainSystem_of_solvesLinearSystem_totalForcing`.
- `\label{into_lemma}`,
  `\label{I_t estimate}`: `norm_remainderForcing_le`, `exists_norm_remainderForcing_le`,
  `exists_norm_perturbationForcing_le`, `exists_norm_perturbationForcing_le_xiParam`,
  `exists_norm_totalForcing_le`, `exists_norm_totalForcing_le_xiParam`.
- `\label{contraction_lemma}`, `\label{J_1 result}`:
  `norm_remainderForcing_sub_le_of_norm_le`, `exists_norm_remainderForcing_sub_le`,
  `exists_norm_remainderForcing_sub_le_coupled`, `exists_norm_perturbationForcing_sub_le`,
  `exists_norm_perturbationForcing_sub_le_coupled`, `exists_norm_totalForcing_sub_le`,
  `exists_norm_totalForcing_sub_le_coupled`.

## Formalization Notes

None.
-/

public section

open Filter InnerProductSpace Metric Set Topology
open scoped ContDiff Gradient RealInnerProductSpace

namespace Papers.arxiv_2503_09818

/-! ### 1. Pointwise Forcing Functions and Bundled Weighted Operators -/

/-- Pointwise first-order Taylor remainder
`‖∇ w_t(x) + ∇ ζ(x)‖ ^ p - ‖∇ w_t(x)‖ ^ p - p * ‖∇ w_t(x)‖ ^ (p - 2) * ⟪∇ w_t(x), ∇ ζ(x)⟫_ℝ`
around `w_t = radialModel N p t` on `EuclideanSpace ℝ (Fin N)`. -/
noncomputable def remainderForcingFun (N : ℕ) (p t : ℝ) (ζ : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  ‖∇ (radialModel N p t) x + ∇ ζ x‖ ^ p - ‖∇ (radialModel N p t) x‖ ^ p -
    p * ‖∇ (radialModel N p t) x‖ ^ (p - 2) * ⟪∇ (radialModel N p t) x, ∇ ζ x⟫_ℝ

/-- Definitional expansion of `remainderForcingFun`. -/
theorem remainderForcingFun_def (N : ℕ) (p t : ℝ) (ζ : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    remainderForcingFun N p t ζ x =
      ‖∇ (radialModel N p t) x + ∇ ζ x‖ ^ p - ‖∇ (radialModel N p t) x‖ ^ p -
        p * ‖∇ (radialModel N p t) x‖ ^ (p - 2) * ⟪∇ (radialModel N p t) x, ∇ ζ x⟫_ℝ := by rfl

/-- Pointwise coefficient-perturbation forcing `κ(x) * ‖∇ w_t(x) + ∇ ζ(x)‖ ^ p` around
`w_t = radialModel N p t` on `EuclideanSpace ℝ (Fin N)`. -/
noncomputable def perturbationForcingFun (N : ℕ) (p t : ℝ) (κ ζ : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  κ x * ‖∇ (radialModel N p t) x + ∇ ζ x‖ ^ p

/-- Definitional expansion of `perturbationForcingFun`. -/
theorem perturbationForcingFun_def (N : ℕ) (p t : ℝ) (κ ζ : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    perturbationForcingFun N p t κ ζ x = κ x * ‖∇ (radialModel N p t) x + ∇ ζ x‖ ^ p := by rfl

private lemma puncturedBall_one_subset_closedBall (N : ℕ) :
    puncturedBall N 1 ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1 := fun _ hx ↦
  Metric.mem_closedBall.mpr (by simpa using (mem_puncturedBall_iff.mp hx).1.le)

private lemma bddAbove_image_abs_closedBall {N : ℕ} {κ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hκ : ContinuousOn κ (Metric.closedBall 0 1)) :
    BddAbove ((fun z ↦ |κ z|) '' Metric.closedBall 0 1) :=
  ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin N)) 1).image_of_continuousOn
    (continuous_abs.comp_continuousOn hκ)).bddAbove

private lemma abs_le_sSup_closedBall {N : ℕ} {κ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hκ : ContinuousOn κ (Metric.closedBall 0 1)) {x : EuclideanSpace ℝ (Fin N)}
    (hx : x ∈ Metric.closedBall 0 1) :
    |κ x| ≤ sSup ((fun z ↦ |κ z|) '' Metric.closedBall 0 1) :=
  le_csSup (bddAbove_image_abs_closedBall hκ) ⟨x, hx, rfl⟩

private lemma sSup_closedBall_nonneg {N : ℕ} {κ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hκ : ContinuousOn κ (Metric.closedBall 0 1)) :
    0 ≤ sSup ((fun z ↦ |κ z|) '' Metric.closedBall 0 1) :=
  (abs_nonneg (κ 0)).trans (abs_le_sSup_closedBall hκ (Metric.mem_closedBall_self zero_le_one))

private lemma bddAbove_image_abs_ball_zero {N : ℕ} {κ : EuclideanSpace ℝ (Fin N) → ℝ} {δ : ℝ}
    (hκ : ContinuousOn κ (Metric.closedBall 0 1)) (hδ1 : δ ≤ 1) :
    BddAbove ((fun z ↦ |κ z|) '' Metric.ball 0 δ) :=
  (bddAbove_image_abs_closedBall hκ).mono
    (Set.image_mono (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall hδ1)))

private lemma sSup_abs_ball_zero_nonneg {N : ℕ} {κ : EuclideanSpace ℝ (Fin N) → ℝ} {δ : ℝ}
    (hκ : ContinuousOn κ (Metric.closedBall 0 1)) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    0 ≤ sSup ((fun z ↦ |κ z|) '' Metric.ball 0 δ) :=
  (abs_nonneg (κ 0)).trans
    (le_csSup (bddAbove_image_abs_ball_zero hκ hδ1) ⟨0, Metric.mem_ball_self hδ0, rfl⟩)

private lemma abs_mul_le_ball_annulus_split {N : ℕ} {κ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hκ : ContinuousOn κ (Metric.closedBall 0 1)) {δ a W B T C : ℝ}
    (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (ha : 0 ≤ a) (hW0 : 0 ≤ W) (hT0 : 0 ≤ T) (hC0 : 0 ≤ C)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ puncturedBall N 1) (hWB : W ≤ B)
    (hWT : δ ≤ ‖x‖ → W ≤ T) (haB : a * B ≤ C)
    (haM : a * sSup ((fun z ↦ |κ z|) '' Metric.closedBall 0 1) ≤ C) :
    a * |κ x| * W ≤ C * sSup ((fun z ↦ |κ z|) '' Metric.ball 0 δ) + C * T := by
  set Sδ := sSup ((fun z ↦ |κ z|) '' Metric.ball 0 δ)
  have hSδ : 0 ≤ Sδ := sSup_abs_ball_zero_nonneg hκ hδ.1 hδ.2.le
  rcases lt_or_ge ‖x‖ δ with hxδ | hδx
  · have hκ_ball : |κ x| ≤ Sδ :=
      le_csSup (bddAbove_image_abs_ball_zero hκ hδ.2.le) ⟨x, by simpa using hxδ, rfl⟩
    calc a * |κ x| * W
        ≤ a * Sδ * B :=
          mul_le_mul (mul_le_mul_of_nonneg_left hκ_ball ha) hWB hW0 (mul_nonneg ha hSδ)
      _ = (a * B) * Sδ := by ring
      _ ≤ C * Sδ + C * T := (mul_le_mul_of_nonneg_right haB hSδ).trans
          (le_add_of_nonneg_right (mul_nonneg hC0 hT0))
  · have hκ_cb := abs_le_sSup_closedBall hκ (puncturedBall_one_subset_closedBall N hx)
    calc a * |κ x| * W
        ≤ (a * sSup ((fun z ↦ |κ z|) '' Metric.closedBall 0 1)) * T :=
          mul_le_mul (mul_le_mul_of_nonneg_left hκ_cb ha) (hWT hδx) hW0
            (mul_nonneg ha (sSup_closedBall_nonneg hκ))
      _ ≤ C * Sδ + C * T := (mul_le_mul_of_nonneg_right haM hT0).trans
          (le_add_of_nonneg_left (mul_nonneg hC0 hSδ))

private lemma norm_add_rpow_le_four_mul {E : Type*} [NormedAddCommGroup E] {p : ℝ}
    (hp0 : 0 ≤ p) (hp2 : p ≤ 2) (u v : E) : ‖u + v‖ ^ p ≤ 4 * (‖u‖ ^ p + ‖v‖ ^ p) := by
  have hmax : (max ‖u‖ ‖v‖) ^ p ≤ ‖u‖ ^ p + ‖v‖ ^ p := by
    rcases max_cases ‖u‖ ‖v‖ with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
    · linarith [Real.rpow_nonneg (norm_nonneg v) p]
    · linarith [Real.rpow_nonneg (norm_nonneg u) p]
  have hle2 : ‖u + v‖ ≤ 2 * max ‖u‖ ‖v‖ := by
    linarith [norm_add_le u v, le_max_left ‖u‖ ‖v‖, le_max_right ‖u‖ ‖v‖]
  have h2p : (2 : ℝ) ^ p ≤ 4 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) hp2).trans_eq (by norm_num)
  calc ‖u + v‖ ^ p
      ≤ (2 * max ‖u‖ ‖v‖) ^ p := Real.rpow_le_rpow (norm_nonneg _) hle2 hp0
    _ = (2 : ℝ) ^ p * (max ‖u‖ ‖v‖) ^ p :=
        Real.mul_rpow (by norm_num) (le_trans (norm_nonneg u) (le_max_left _ _))
    _ ≤ 4 * (‖u‖ ^ p + ‖v‖ ^ p) := by gcongr

private lemma continuousOn_gradient_puncturedBall {N : ℕ} {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : ContDiffOn ℝ 1 u (puncturedBall N 1)) : ContinuousOn (∇ u) (puncturedBall N 1) :=
  (toDual ℝ (EuclideanSpace ℝ (Fin N))).symm.continuous.comp_continuousOn
    (hu.continuousOn_fderiv_of_isOpen (isOpen_puncturedBall N 1) le_rfl)

private lemma norm_gradient_radialModel_pos {N : ℕ} {p t : ℝ} (hN : 3 ≤ N)
    (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p) (ht : 0 ≤ t) {x : EuclideanSpace ℝ (Fin N)}
    (hx : x ≠ 0) : 0 < ‖∇ (radialModel N p t) x‖ := by
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  rw [norm_gradient_radialModel hN hp_lo ht hx]
  exact inv_pos.mpr (Real.rpow_pos_of_pos
    (add_pos_of_nonneg_of_pos (mul_nonneg ht (Real.rpow_nonneg hr.le _))
      (mul_pos (betaParam_pos hN hp_lo) hr)) _)

private lemma continuousOn_remainderForcingFun {N : ℕ} {p t : ℝ} (hN : 3 ≤ N)
    (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p) (ht : 0 ≤ t) (ζ : WeightedC1ZeroSpace N p) :
    ContinuousOn (remainderForcingFun N p t ζ) (puncturedBall N 1) := by
  have hp0 : 0 ≤ p := (zero_lt_one.trans (one_lt_p_of_div_lt hN hp_lo)).le
  have hgw :=
    continuousOn_gradient_puncturedBall ((contDiffOn_radialModel hN hp_lo ht).of_le one_le_two)
  have hgζ := continuousOn_gradient_puncturedBall ζ.contDiffOn_puncturedBall
  have hw_p2 := hgw.norm.rpow_const (p := p - 2) fun _ hx ↦
    Or.inl (norm_gradient_radialModel_pos hN hp_lo ht (mem_puncturedBall_iff.mp hx).2).ne'
  exact (((hgw.add hgζ).norm.rpow_const fun _ _ ↦ Or.inr hp0).sub
    (hgw.norm.rpow_const fun _ _ ↦ Or.inr hp0)).sub
      ((continuousOn_const.mul hw_p2).mul (hgw.inner hgζ))

private lemma weighted_abs_remainderForcingFun_le {N : ℕ} {p t : ℝ} (hN : 3 ≤ N)
    (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p) (hp_hi : p ≤ 2) (ζ : WeightedC1ZeroSpace N p)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ puncturedBall N 1) :
    ‖x‖ ^ (sigmaParam p + 2) * |remainderForcingFun N p t ζ x| ≤ (8 * p) * ‖ζ‖ ^ p := by
  have hp1 : 1 < p := one_lt_p_of_div_lt hN hp_lo
  have hrem := abs_norm_rpow_sub_linear_le hp1 hp_hi
    (∇ (radialModel N p t) x) (∇ (ζ : EuclideanSpace ℝ (Fin N) → ℝ) x)
  have hw_grad :
      ‖x‖ ^ (sigmaParam p + 2) * ‖∇ (ζ : EuclideanSpace ℝ (Fin N) → ℝ) x‖ ^ p =
        (‖x‖ ^ (sigmaParam p + 1) * ‖∇ (ζ : EuclideanSpace ℝ (Fin N) → ℝ) x‖) ^ p := by
    rw [← sigmaParam_add_one_mul_self hp1.ne', Real.rpow_mul (norm_nonneg x),
      ← Real.mul_rpow (Real.rpow_nonneg (norm_nonneg x) _) (norm_nonneg _)]
  have hgrad_le := Real.rpow_le_rpow
    (mul_nonneg (Real.rpow_nonneg (norm_nonneg x) _) (norm_nonneg _))
    (ζ.weighted_grad_le_norm hx) (z := p) (by linarith)
  rw [remainderForcingFun_def]
  exact (mul_le_mul_of_nonneg_left hrem (Real.rpow_nonneg (norm_nonneg x) _)).trans
    ((by rw [← hw_grad]; ring :
      ‖x‖ ^ (sigmaParam p + 2) * ((8 * p) * ‖∇ (ζ : _ → ℝ) x‖ ^ p) =
        (8 * p) * (‖x‖ ^ (sigmaParam p + 1) * ‖∇ (ζ : _ → ℝ) x‖) ^ p).trans_le
      (mul_le_mul_of_nonneg_left hgrad_le (by linarith)))

private lemma continuousOn_perturbationForcingFun {N : ℕ} {p t : ℝ}
    {κ : EuclideanSpace ℝ (Fin N) → ℝ} (hN : 3 ≤ N) (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p)
    (ht : 0 ≤ t) (hκ : ContinuousOn κ (Metric.closedBall 0 1)) (ζ : WeightedC1ZeroSpace N p) :
    ContinuousOn (perturbationForcingFun N p t κ ζ) (puncturedBall N 1) := by
  have hp0 : 0 ≤ p := (zero_lt_one.trans (one_lt_p_of_div_lt hN hp_lo)).le
  have hgw :=
    continuousOn_gradient_puncturedBall ((contDiffOn_radialModel hN hp_lo ht).of_le one_le_two)
  have hgζ := continuousOn_gradient_puncturedBall ζ.contDiffOn_puncturedBall
  exact (hκ.mono (puncturedBall_one_subset_closedBall N)).mul
    ((hgw.add hgζ).norm.rpow_const fun _ _ ↦ Or.inr hp0)

private lemma weighted_perturbationForcingFun_pointwise {N : ℕ} {p : ℝ} (t : ℝ)
    (κ : EuclideanSpace ℝ (Fin N) → ℝ) (hN : 3 ≤ N) (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p)
    (hp_hi : p ≤ 2) (ζ : WeightedC1ZeroSpace N p) {x : EuclideanSpace ℝ (Fin N)}
    (hx : x ∈ puncturedBall N 1) :
    ‖x‖ ^ (sigmaParam p + 2) * |perturbationForcingFun N p t κ ζ x| ≤
      4 * |κ x| * ((‖x‖ ^ (sigmaParam p + 1) * ‖∇ (radialModel N p t) x‖) ^ p + ‖ζ‖ ^ p) := by
  have hp1 : 1 < p := one_lt_p_of_div_lt hN hp_lo
  have hp0 : 0 ≤ p := (zero_lt_one.trans hp1).le
  have hpow4 := norm_add_rpow_le_four_mul hp0 hp_hi
    (∇ (radialModel N p t) x) (∇ (ζ : EuclideanSpace ℝ (Fin N) → ℝ) x)
  have hw_mul (v : EuclideanSpace ℝ (Fin N)) :
      ‖x‖ ^ (sigmaParam p + 2) * ‖v‖ ^ p = (‖x‖ ^ (sigmaParam p + 1) * ‖v‖) ^ p := by
    rw [← sigmaParam_add_one_mul_self hp1.ne', Real.rpow_mul (norm_nonneg x),
      ← Real.mul_rpow (Real.rpow_nonneg (norm_nonneg x) _) (norm_nonneg v)]
  have hζ_pow := Real.rpow_le_rpow
    (mul_nonneg (Real.rpow_nonneg (norm_nonneg x) _) (norm_nonneg _))
    (ζ.weighted_grad_le_norm hx) hp0
  rw [perturbationForcingFun_def, abs_mul, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]
  calc ‖x‖ ^ (sigmaParam p + 2) * (|κ x| * ‖∇ (radialModel N p t) x + ∇ (ζ : _ → ℝ) x‖ ^ p)
      ≤ ‖x‖ ^ (sigmaParam p + 2) *
          (|κ x| * (4 * (‖∇ (radialModel N p t) x‖ ^ p + ‖∇ (ζ : _ → ℝ) x‖ ^ p))) := by gcongr
    _ = 4 * |κ x| * ((‖x‖ ^ (sigmaParam p + 1) * ‖∇ (radialModel N p t) x‖) ^ p +
          (‖x‖ ^ (sigmaParam p + 1) * ‖∇ (ζ : _ → ℝ) x‖) ^ p) := by
        rw [← hw_mul, ← hw_mul]; ring
    _ ≤ 4 * |κ x| * ((‖x‖ ^ (sigmaParam p + 1) * ‖∇ (radialModel N p t) x‖) ^ p + ‖ζ‖ ^ p) := by
        gcongr

private lemma weighted_abs_perturbationForcingFun_le_uniform {N : ℕ} {p t : ℝ}
    {κ : EuclideanSpace ℝ (Fin N) → ℝ} (hN : 3 ≤ N) (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p)
    (hp_hi : p ≤ 2) (ht : 0 ≤ t) (hκ : ContinuousOn κ (Metric.closedBall 0 1))
    (ζ : WeightedC1ZeroSpace N p) {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ puncturedBall N 1) :
    ‖x‖ ^ (sigmaParam p + 2) * |perturbationForcingFun N p t κ ζ x| ≤
      4 * sSup ((fun z ↦ |κ z|) '' Metric.closedBall 0 1) *
        (cBetaParam N p ^ p + ‖ζ‖ ^ p) := by
  have hp0 : 0 ≤ p := (zero_lt_one.trans (one_lt_p_of_div_lt hN hp_lo)).le
  have hκ_le := abs_le_sSup_closedBall hκ (puncturedBall_one_subset_closedBall N hx)
  have hw_le := Real.rpow_le_rpow
    (mul_nonneg (Real.rpow_nonneg (norm_nonneg x) _) (norm_nonneg _))
    (rpow_mul_norm_gradient_radialModel_le hN hp_lo ht (mem_puncturedBall_iff.mp hx).2) hp0
  refine (weighted_perturbationForcingFun_pointwise t κ hN hp_lo hp_hi ζ hx).trans ?_
  exact mul_le_mul (mul_le_mul_of_nonneg_left hκ_le (by norm_num)) (add_le_add hw_le le_rfl)
    (add_nonneg (Real.rpow_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg x) _)
      (norm_nonneg _)) p) (Real.rpow_nonneg (WeightedC1ZeroSpace.norm_nonneg ζ) p))
    (mul_nonneg (by norm_num) (sSup_closedBall_nonneg hκ))

/-- Bundled nonlinear gradient-power Taylor remainder operator sending `ζ : WeightedC1ZeroSpace N p`
to `remainderForcingFun N p t ζ` in `WeightedC0Space N p` when `3 ≤ N`, `N / (N - 1) < p < 2`, and
`0 ≤ t`, and to `0` outside that parameter regime. -/
noncomputable def remainderForcing (N : ℕ) (p t : ℝ)
    (ζ : WeightedC1ZeroSpace N p) : WeightedC0Space N p := by
  classical
  exact if h : 3 ≤ N ∧ (N : ℝ) / ((N : ℝ) - 1) < p ∧ p < 2 ∧ 0 ≤ t then
    WeightedC0Space.ofContinuousOn (remainderForcingFun N p t ζ)
      (continuousOn_remainderForcingFun h.1 h.2.1 h.2.2.2 ζ)
      (mul_nonneg (by linarith [one_lt_p_of_div_lt h.1 h.2.1])
        (Real.rpow_nonneg (WeightedC1ZeroSpace.norm_nonneg ζ) p))
      (fun _ hx ↦ weighted_abs_remainderForcingFun_le h.1 h.2.1 h.2.2.1.le ζ hx)
  else 0

/-- Definitional expansion of `remainderForcing` in the admissible parameter regime. -/
theorem remainderForcing_def {N : ℕ} {p t : ℝ} (hN : 3 ≤ N) (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p)
    (hp_hi : p < 2) (ht : 0 ≤ t) (ζ : WeightedC1ZeroSpace N p) :
    ((remainderForcing N p t ζ : WeightedC0Space N p) : EuclideanSpace ℝ (Fin N) → ℝ) =
      (puncturedBall N 1).indicator (remainderForcingFun N p t ζ) := by
  unfold remainderForcing; split_ifs with h
  exacts [WeightedC0Space.ofContinuousOn_def _ _ _ _, absurd ⟨hN, hp_lo, hp_hi, ht⟩ h]

/-- Outside the admissible parameter regime, `remainderForcing N p t ζ` is `0`. -/
theorem remainderForcing_eq_zero_of_not {N : ℕ} {p t : ℝ}
    (h : ¬ (3 ≤ N ∧ (N : ℝ) / ((N : ℝ) - 1) < p ∧ p < 2 ∧ 0 ≤ t))
    (ζ : WeightedC1ZeroSpace N p) : remainderForcing N p t ζ = 0 := by
  unfold remainderForcing; split_ifs with h'; exacts [absurd h' h, rfl]

@[simp, grind =]
theorem remainderForcing_apply_of_mem_puncturedBall {N : ℕ} {p t : ℝ} (hN : 3 ≤ N)
    (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p) (hp_hi : p < 2) (ht : 0 ≤ t)
    (ζ : WeightedC1ZeroSpace N p) {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ puncturedBall N 1) :
    remainderForcing N p t ζ x = remainderForcingFun N p t ζ x := by
  rw [congr_fun (remainderForcing_def hN hp_lo hp_hi ht ζ) x, Set.indicator_of_mem hx]

/-- Bundled coefficient-perturbation forcing operator sending `ζ : WeightedC1ZeroSpace N p` to
`perturbationForcingFun N p t κ ζ` in `WeightedC0Space N p` when `3 ≤ N`, `N / (N - 1) < p < 2`,
`0 ≤ t`, and `κ` is continuous on `Metric.closedBall 0 1`, and to `0` otherwise. -/
noncomputable def perturbationForcing (N : ℕ) (p t : ℝ) (κ : EuclideanSpace ℝ (Fin N) → ℝ)
    (ζ : WeightedC1ZeroSpace N p) : WeightedC0Space N p := by
  classical
  exact if h : 3 ≤ N ∧ (N : ℝ) / ((N : ℝ) - 1) < p ∧ p < 2 ∧ 0 ≤ t ∧
      ContinuousOn κ (Metric.closedBall 0 1) then
    WeightedC0Space.ofContinuousOn (perturbationForcingFun N p t κ ζ)
      (continuousOn_perturbationForcingFun h.1 h.2.1 h.2.2.2.1 h.2.2.2.2 ζ)
      (mul_nonneg (mul_nonneg (by norm_num) (sSup_closedBall_nonneg h.2.2.2.2))
        (add_nonneg (Real.rpow_nonneg (cBetaParam_pos h.1 h.2.1).le p)
          (Real.rpow_nonneg (WeightedC1ZeroSpace.norm_nonneg ζ) p)))
      (fun _ hx ↦ weighted_abs_perturbationForcingFun_le_uniform
        h.1 h.2.1 h.2.2.1.le h.2.2.2.1 h.2.2.2.2 ζ hx)
  else 0

/-- Definitional expansion of `perturbationForcing` in the admissible parameter regime. -/
theorem perturbationForcing_def {N : ℕ} {p t : ℝ} {κ : EuclideanSpace ℝ (Fin N) → ℝ} (hN : 3 ≤ N)
    (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p) (hp_hi : p < 2) (ht : 0 ≤ t)
    (hκ : ContinuousOn κ (Metric.closedBall 0 1)) (ζ : WeightedC1ZeroSpace N p) :
    ((perturbationForcing N p t κ ζ : WeightedC0Space N p) : EuclideanSpace ℝ (Fin N) → ℝ) =
      (puncturedBall N 1).indicator (perturbationForcingFun N p t κ ζ) := by
  unfold perturbationForcing; split_ifs with h
  exacts [WeightedC0Space.ofContinuousOn_def _ _ _ _, absurd ⟨hN, hp_lo, hp_hi, ht, hκ⟩ h]

/-- Outside the admissible parameter and continuity regime, `perturbationForcing N p t κ ζ` is
`0`. -/
theorem perturbationForcing_eq_zero_of_not {N : ℕ} {p t : ℝ} {κ : EuclideanSpace ℝ (Fin N) → ℝ}
    (h : ¬ (3 ≤ N ∧ (N : ℝ) / ((N : ℝ) - 1) < p ∧ p < 2 ∧ 0 ≤ t ∧
      ContinuousOn κ (Metric.closedBall 0 1)))
    (ζ : WeightedC1ZeroSpace N p) : perturbationForcing N p t κ ζ = 0 := by
  unfold perturbationForcing; split_ifs with h'; exacts [absurd h' h, rfl]

@[simp, grind =]
theorem perturbationForcing_apply_of_mem_puncturedBall {N : ℕ} {p t : ℝ}
    {κ : EuclideanSpace ℝ (Fin N) → ℝ} (hN : 3 ≤ N) (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p)
    (hp_hi : p < 2) (ht : 0 ≤ t) (hκ : ContinuousOn κ (Metric.closedBall 0 1))
    (ζ : WeightedC1ZeroSpace N p) {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ puncturedBall N 1) :
    perturbationForcing N p t κ ζ x = perturbationForcingFun N p t κ ζ x := by
  rw [congr_fun (perturbationForcing_def hN hp_lo hp_hi ht hκ ζ) x, Set.indicator_of_mem hx]

/-- Combined nonlinear forcing operator `perturbationForcing N p t κ ζ + remainderForcing N p t ζ`
in `WeightedC0Space N p`. -/
noncomputable def totalForcing (N : ℕ) (p t : ℝ) (κ : EuclideanSpace ℝ (Fin N) → ℝ)
    (ζ : WeightedC1ZeroSpace N p) : WeightedC0Space N p :=
  perturbationForcing N p t κ ζ + remainderForcing N p t ζ

/-- Definitional expansion of `totalForcing`. -/
theorem totalForcing_def (N : ℕ) (p t : ℝ) (κ : EuclideanSpace ℝ (Fin N) → ℝ)
    (ζ : WeightedC1ZeroSpace N p) :
    totalForcing N p t κ ζ = perturbationForcing N p t κ ζ + remainderForcing N p t ζ := by rfl

@[simp, grind =]
theorem totalForcing_apply_of_mem_puncturedBall {N : ℕ} {p t : ℝ}
    {κ : EuclideanSpace ℝ (Fin N) → ℝ} (hN : 3 ≤ N) (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p)
    (hp_hi : p < 2) (ht : 0 ≤ t) (hκ : ContinuousOn κ (Metric.closedBall 0 1))
    (ζ : WeightedC1ZeroSpace N p) {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ puncturedBall N 1) :
    totalForcing N p t κ ζ x =
      perturbationForcingFun N p t κ ζ x + remainderForcingFun N p t ζ x := by
  rw [totalForcing_def, WeightedC0Space.add_apply,
    perturbationForcing_apply_of_mem_puncturedBall hN hp_lo hp_hi ht hκ ζ hx,
    remainderForcing_apply_of_mem_puncturedBall hN hp_lo hp_hi ht ζ hx]

/-! ### 2. Nonlinear Forcing Norm Bounds in Weighted Spaces -/

/-- If `κ` is continuous on `Metric.closedBall 0 1` and vanishes at the origin, then
`sSup ((fun z ↦ |κ z|) '' Metric.ball 0 δ) → 0` as `δ → 0⁺`. -/
theorem tendsto_sSup_abs_ball_zero {N : ℕ} {κ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hκ : ContinuousOn κ (Metric.closedBall 0 1)) (hκ0 : κ 0 = 0) :
    Tendsto (fun δ ↦ sSup ((fun z ↦ |κ z|) '' Metric.ball 0 δ)) (𝓝[>] 0) (𝓝 0) := by
  have hκ_at : ContinuousAt (fun z ↦ |κ z|) 0 :=
    continuous_abs.continuousAt.comp
      ((hκ 0 (Metric.mem_closedBall_self zero_le_one)).continuousAt
        (Metric.closedBall_mem_nhds 0 zero_lt_one))
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨δ₀, hδ₀, hball⟩ := Metric.continuousAt_iff.mp hκ_at (ε / 2) (half_pos hε)
  filter_upwards [Ioo_mem_nhdsGT (lt_min hδ₀ zero_lt_one)] with δ hδ
  have hnonneg := sSup_abs_ball_zero_nonneg hκ hδ.1 (hδ.2.trans_le (min_le_right _ _)).le
  have hle : sSup ((fun z ↦ |κ z|) '' Metric.ball 0 δ) ≤ ε / 2 := by
    refine csSup_le ⟨|κ 0|, 0, Metric.mem_ball_self hδ.1, rfl⟩ ?_
    rintro _ ⟨z, hz, rfl⟩
    have hdist := hball ((Metric.mem_ball.mp hz).trans (hδ.2.trans_le (min_le_left _ _)))
    rw [hκ0, abs_zero, Real.dist_eq, sub_zero, abs_abs] at hdist; exact hdist.le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]; exact hle.trans_lt (half_lt_self hε)

/-- Explicit weighted `C⁰` bound `‖remainderForcing N p t ζ‖ ≤ (8 * p) * ‖ζ‖ ^ p`. -/
theorem norm_remainderForcing_le {N : ℕ} {p t : ℝ} (hN : 3 ≤ N)
    (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p) (hp_hi : p < 2) (ht : 0 ≤ t)
    (ζ : WeightedC1ZeroSpace N p) : ‖remainderForcing N p t ζ‖ ≤ (8 * p) * ‖ζ‖ ^ p := by
  unfold remainderForcing; split_ifs with h
  exacts [WeightedC0Space.norm_ofContinuousOn_le _ _ _ _, absurd ⟨hN, hp_lo, hp_hi, ht⟩ h]

/-- Explicit weighted `C⁰` bound `‖remainderForcing N p t ζ‖ ≤ (8 * p) * R ^ p` for `‖ζ‖ ≤ R`. -/
theorem norm_remainderForcing_le_of_norm_le {N : ℕ} {p t R : ℝ} (hN : 3 ≤ N)
    (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p) (hp_hi : p < 2) (ht : 0 ≤ t)
    {ζ : WeightedC1ZeroSpace N p} (hζ : ‖ζ‖ ≤ R) :
    ‖remainderForcing N p t ζ‖ ≤ (8 * p) * R ^ p := by
  have hp1 : 1 < p := one_lt_p_of_div_lt hN hp_lo
  exact (norm_remainderForcing_le hN hp_lo hp_hi ht ζ).trans
    (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (WeightedC1ZeroSpace.norm_nonneg ζ) hζ (by linarith)) (by linarith))

/-- Uniform `R ^ p` bound on `remainderForcing` over balls in `WeightedC1ZeroSpace N p`. -/
theorem exists_norm_remainderForcing_le {N : ℕ} {p : ℝ} (hN : 3 ≤ N)
    (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p) (hp_hi : p < 2) :
    ∃ C > 0, ∀ t > 1, ∀ R ∈ Set.Ioo (0 : ℝ) 1, ∀ ψ : WeightedC1ZeroSpace N p,
      ‖ψ‖ ≤ R → ‖remainderForcing N p t ψ‖ ≤ C * R ^ p := by
  have hp1 : 1 < p := one_lt_p_of_div_lt hN hp_lo
  exact ⟨8 * p, by linarith, fun _ ht _ _ _ hψ ↦
    norm_remainderForcing_le_of_norm_le hN hp_lo hp_hi (zero_lt_one.trans ht).le hψ⟩

private lemma weighted_grad_radialModel_rpow_p_le_of_le_norm {N : ℕ} {p t δ : ℝ} (hN : 3 ≤ N)
    (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p) (ht : 0 < t) (hδ : 0 < δ)
    {x : EuclideanSpace ℝ (Fin N)} (hδx : δ ≤ ‖x‖) :
    (‖x‖ ^ (sigmaParam p + 1) * ‖∇ (radialModel N p t) x‖) ^ p ≤
      1 / (t ^ (p / (p - 1)) * δ ^ ((xiParam N p - 1) * (p / (p - 1)))) := by
  have hp1 : 1 < p := one_lt_p_of_div_lt hN hp_lo
  have hxi1 : 0 < xiParam N p - 1 := xiParam_sub_one_pos hN hp_lo
  have hx0 : x ≠ 0 := norm_pos_iff.mp (hδ.trans_le hδx)
  set A := t * ‖x‖ ^ (xiParam N p - 1) + betaParam N p
  have htδ_pos : 0 < t * δ ^ (xiParam N p - 1) := mul_pos ht (Real.rpow_pos_of_pos hδ _)
  have hA_ge : t * δ ^ (xiParam N p - 1) ≤ A :=
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hδ.le hδx hxi1.le) ht.le).trans
      (le_add_of_nonneg_right (betaParam_pos hN hp_lo).le)
  have hA_pos : 0 < A := htδ_pos.trans_le hA_ge
  have hexp_nn : 0 ≤ p / (p - 1) := div_nonneg (zero_lt_one.trans hp1).le (sub_pos.mpr hp1).le
  rw [rpow_mul_norm_gradient_radialModel hN hp_lo ht.le hx0]
  change ((A ^ (1 / (p - 1)))⁻¹) ^ p ≤ _
  rw [Real.inv_rpow (Real.rpow_nonneg hA_pos.le _), ← Real.rpow_mul hA_pos.le,
    one_div_mul_eq_div, ← one_div, Real.rpow_mul hδ.le,
    ← Real.mul_rpow ht.le (Real.rpow_nonneg hδ.le _)]
  exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos htδ_pos _)
    (Real.rpow_le_rpow htδ_pos.le hA_ge hexp_nn)

private lemma dim_exp_eq_xiParam {N : ℕ} {p : ℝ} (hN : 3 ≤ N)
    (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p) :
    ((N : ℝ) - 1) * p - sigmaParam p - 2 = (xiParam N p - 1) * (p / (p - 1)) := by
  rw [dim_sub_one_mul_p_sub_sigmaParam_sub_two (one_lt_p_of_div_lt hN hp_lo).ne', mul_div_assoc]

/-- Weighted `C⁰` bound on `perturbationForcing` with small-ball/annulus splitting at `δ ∈ (0, 1)`
and radial exponent `(xiParam N p - 1) * (p / (p - 1))`. -/
theorem exists_norm_perturbationForcing_le_xiParam {N : ℕ} {p : ℝ}
    {κ : EuclideanSpace ℝ (Fin N) → ℝ} (hN : 3 ≤ N) (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p)
    (hp_hi : p < 2) (hκ : ContinuousOn κ (Metric.closedBall 0 1)) :
    ∃ C > 0, ∀ R ∈ Set.Ioo (0 : ℝ) 1, ∀ δ ∈ Set.Ioo (0 : ℝ) 1, ∀ t > 0,
      ∀ ψ : WeightedC1ZeroSpace N p, ‖ψ‖ ≤ R →
        ‖perturbationForcing N p t κ ψ‖ ≤
          C * (R ^ p + sSup ((fun z ↦ |κ z|) '' Metric.ball 0 δ) +
            1 / (t ^ (p / (p - 1)) * δ ^ ((xiParam N p - 1) * (p / (p - 1))))) := by
  have hp0 : 0 ≤ p := (zero_lt_one.trans (one_lt_p_of_div_lt hN hp_lo)).le
  set Mκ := sSup ((fun z ↦ |κ z|) '' Metric.closedBall 0 1)
  have hMκ : 0 ≤ Mκ := sSup_closedBall_nonneg hκ
  have hcβ_pos : 0 < cBetaParam N p ^ p := Real.rpow_pos_of_pos (cBetaParam_pos hN hp_lo) p
  set C := 4 * (Mκ + cBetaParam N p ^ p + 1)
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun R hR δ hδ t ht ψ hψ ↦ ?_⟩
  set Sδ := sSup ((fun z ↦ |κ z|) '' Metric.ball 0 δ)
  set Tδ := 1 / (t ^ (p / (p - 1)) * δ ^ ((xiParam N p - 1) * (p / (p - 1))))
  have hSδ : 0 ≤ Sδ := sSup_abs_ball_zero_nonneg hκ hδ.1 hδ.2.le
  have hTδ : 0 ≤ Tδ :=
    one_div_nonneg.mpr (mul_nonneg (Real.rpow_nonneg ht.le _) (Real.rpow_nonneg hδ.1.le _))
  have hRp : 0 ≤ R ^ p := Real.rpow_nonneg hR.1.le p
  refine (WeightedC0Space.norm_le_iff (by positivity)).mpr fun x hx ↦ ?_
  rw [perturbationForcing_apply_of_mem_puncturedBall hN hp_lo hp_hi ht.le hκ ψ hx]
  have hκx_le : |κ x| ≤ Mκ := abs_le_sSup_closedBall hκ (puncturedBall_one_subset_closedBall N hx)
  have hψ_le : ‖ψ‖ ^ p ≤ R ^ p := Real.rpow_le_rpow (WeightedC1ZeroSpace.norm_nonneg ψ) hψ hp0
  have hpt := weighted_perturbationForcingFun_pointwise t κ hN hp_lo hp_hi.le ψ hx
  have hterm2 : 4 * |κ x| * ‖ψ‖ ^ p ≤ C * R ^ p :=
    (mul_le_mul (mul_le_mul_of_nonneg_left hκx_le (by norm_num)) hψ_le
      (Real.rpow_nonneg (WeightedC1ZeroSpace.norm_nonneg ψ) p) (by positivity)).trans
      (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) hRp)
  have hterm1 := abs_mul_le_ball_annulus_split hκ hδ (a := 4)
    (W := (‖x‖ ^ (sigmaParam p + 1) * ‖∇ (radialModel N p t) x‖) ^ p)
    (B := cBetaParam N p ^ p) (T := Tδ) (C := C) (by norm_num) (by positivity) hTδ hC_pos.le hx
    (Real.rpow_le_rpow (mul_nonneg (Real.rpow_nonneg (norm_nonneg x) _) (norm_nonneg _))
      (rpow_mul_norm_gradient_radialModel_le hN hp_lo ht.le (mem_puncturedBall_iff.mp hx).2) hp0)
    (weighted_grad_radialModel_rpow_p_le_of_le_norm hN hp_lo ht hδ.1)
    (by dsimp [C]; linarith) (by dsimp [C]; linarith)
  linarith

/-- Weighted `C⁰` bound on `perturbationForcing` with small-ball/annulus splitting at `δ ∈ (0, 1)`
and dimensional exponent `(N - 1) * p - sigmaParam p - 2`. -/
theorem exists_norm_perturbationForcing_le {N : ℕ} {p : ℝ}
    {κ : EuclideanSpace ℝ (Fin N) → ℝ} (hN : 3 ≤ N) (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p)
    (hp_hi : p < 2) (hκ : ContinuousOn κ (Metric.closedBall 0 1)) :
    ∃ C > 0, ∀ R ∈ Set.Ioo (0 : ℝ) 1, ∀ δ ∈ Set.Ioo (0 : ℝ) 1, ∀ t > 0,
      ∀ ψ : WeightedC1ZeroSpace N p, ‖ψ‖ ≤ R →
        ‖perturbationForcing N p t κ ψ‖ ≤
          C * (R ^ p + sSup ((fun z ↦ |κ z|) '' Metric.ball 0 δ) +
            1 / (t ^ (p / (p - 1)) * δ ^ (((N : ℝ) - 1) * p - sigmaParam p - 2))) := by
  simpa only [dim_exp_eq_xiParam hN hp_lo] using
    exists_norm_perturbationForcing_le_xiParam hN hp_lo hp_hi hκ

/-- Combined weighted `C⁰` bound on `totalForcing` with radial exponent
`(xiParam N p - 1) * (p / (p - 1))`. -/
theorem exists_norm_totalForcing_le_xiParam {N : ℕ} {p : ℝ}
    {κ : EuclideanSpace ℝ (Fin N) → ℝ} (hN : 3 ≤ N) (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p)
    (hp_hi : p < 2) (hκ : ContinuousOn κ (Metric.closedBall 0 1)) :
    ∃ C > 0, ∀ R ∈ Set.Ioo (0 : ℝ) 1, ∀ δ ∈ Set.Ioo (0 : ℝ) 1, ∀ t > 0,
      ∀ ψ : WeightedC1ZeroSpace N p, ‖ψ‖ ≤ R →
        ‖totalForcing N p t κ ψ‖ ≤
          C * (R ^ p + sSup ((fun z ↦ |κ z|) '' Metric.ball 0 δ) +
            1 / (t ^ (p / (p - 1)) * δ ^ ((xiParam N p - 1) * (p / (p - 1))))) := by
  have hp1 : 1 < p := one_lt_p_of_div_lt hN hp_lo
  obtain ⟨C₁, hC₁, hpert⟩ := exists_norm_perturbationForcing_le_xiParam hN hp_lo hp_hi hκ
  refine ⟨C₁ + 8 * p, by linarith, fun R hR δ hδ t ht ψ hψ ↦ ?_⟩
  have hSδ := sSup_abs_ball_zero_nonneg hκ hδ.1 hδ.2.le
  have hTδ : 0 ≤ 1 / (t ^ (p / (p - 1)) * δ ^ ((xiParam N p - 1) * (p / (p - 1)))) :=
    one_div_nonneg.mpr (mul_nonneg (Real.rpow_nonneg ht.le _) (Real.rpow_nonneg hδ.1.le _))
  rw [totalForcing_def]
  exact (norm_add_le _ _).trans
    ((add_le_add (hpert R hR δ hδ t ht ψ hψ)
      (norm_remainderForcing_le_of_norm_le hN hp_lo hp_hi ht.le hψ)).trans (by nlinarith))

/-- Combined weighted `C⁰` bound on `totalForcing` with dimensional exponent
`(N - 1) * p - sigmaParam p - 2`. -/
theorem exists_norm_totalForcing_le {N : ℕ} {p : ℝ}
    {κ : EuclideanSpace ℝ (Fin N) → ℝ} (hN : 3 ≤ N) (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p)
    (hp_hi : p < 2) (hκ : ContinuousOn κ (Metric.closedBall 0 1)) :
    ∃ C > 0, ∀ R ∈ Set.Ioo (0 : ℝ) 1, ∀ δ ∈ Set.Ioo (0 : ℝ) 1, ∀ t > 0,
      ∀ ψ : WeightedC1ZeroSpace N p, ‖ψ‖ ≤ R →
        ‖totalForcing N p t κ ψ‖ ≤
          C * (R ^ p + sSup ((fun z ↦ |κ z|) '' Metric.ball 0 δ) +
            1 / (t ^ (p / (p - 1)) * δ ^ (((N : ℝ) - 1) * p - sigmaParam p - 2))) := by
  simpa only [dim_exp_eq_xiParam hN hp_lo] using
    exists_norm_totalForcing_le_xiParam hN hp_lo hp_hi hκ

/-! ### 3. Nonlinear Forcing Difference Bounds in Weighted Spaces -/

private lemma coupled_forcing_sub_le {N : ℕ} {p R M : ℝ}
    (F : WeightedC1ZeroSpace N p → WeightedC0Space N p) (hM : 0 ≤ M)
    (hb : ∀ ψ₁ ψ₂ : WeightedC1ZeroSpace N p, ‖ψ₁‖ ≤ R → ‖ψ₂‖ ≤ R → ‖F ψ₂ - F ψ₁‖ ≤ M * ‖ψ₂ - ψ₁‖)
    {z₁ z₂ : CoupledC1Space N p} (hz₁ : z₁ ∈ contractionBall N p R)
    (hz₂ : z₂ ∈ contractionBall N p R) :
    ‖F z₂.ofLp.2 - F z₁.ofLp.2‖ ≤ M * ‖z₂ - z₁‖ ∧
      ‖F z₂.ofLp.1 - F z₁.ofLp.1‖ ≤ M * ‖z₂ - z₁‖ := by
  rw [mem_contractionBall_iff] at hz₁ hz₂
  have hfst : ‖z₂.ofLp.1 - z₁.ofLp.1‖ ≤ ‖z₂ - z₁‖ := by
    rw [norm_coupledC1Space]; exact le_add_of_nonneg_right (norm_nonneg (z₂ - z₁).ofLp.2)
  have hsnd : ‖z₂.ofLp.2 - z₁.ofLp.2‖ ≤ ‖z₂ - z₁‖ := by
    rw [norm_coupledC1Space]; exact le_add_of_nonneg_left (norm_nonneg (z₂ - z₁).ofLp.1)
  exact ⟨(hb z₁.ofLp.2 z₂.ofLp.2 hz₁.2 hz₂.2).trans (mul_le_mul_of_nonneg_left hsnd hM),
    (hb z₁.ofLp.1 z₂.ofLp.1 hz₁.1 hz₂.1).trans (mul_le_mul_of_nonneg_left hfst hM)⟩

private lemma rpow_sigma_add_two_split {p : ℝ} (hp : p ≠ 1) {r : ℝ} (hr : 0 < r) :
    r ^ (sigmaParam p + 2) = r ^ ((sigmaParam p + 1) * (p - 1)) * r ^ (sigmaParam p + 1) := by
  have hexp : sigmaParam p + 2 = (sigmaParam p + 1) * (p - 1) + (sigmaParam p + 1) := by
    rw [sigmaParam_add_one_mul_sub_one hp]; ring
  rw [hexp, Real.rpow_add hr]

private lemma weighted_grad_rpow_sub_one_le {N : ℕ} {p : ℝ} (hp1 : 1 < p)
    (ψ : WeightedC1ZeroSpace N p) {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ puncturedBall N 1) :
    ‖x‖ ^ ((sigmaParam p + 1) * (p - 1)) *
        ‖∇ (ψ : EuclideanSpace ℝ (Fin N) → ℝ) x‖ ^ (p - 1) ≤ ‖ψ‖ ^ (p - 1) := by
  rw [Real.rpow_mul (norm_nonneg x),
    ← Real.mul_rpow (Real.rpow_nonneg (norm_nonneg x) _) (norm_nonneg _)]
  exact Real.rpow_le_rpow (mul_nonneg (Real.rpow_nonneg (norm_nonneg x) _) (norm_nonneg _))
    (ψ.weighted_grad_le_norm hx) (by linarith)

private lemma abs_remainderForcingFun_sub_le {N : ℕ} {p t : ℝ} (hp1 : 1 < p) (hp_hi : p ≤ 2)
    (ψ₁ ψ₂ : WeightedC1ZeroSpace N p) {x : EuclideanSpace ℝ (Fin N)}
    (hx : x ∈ puncturedBall N 1) :
    |remainderForcingFun N p t ψ₂ x - remainderForcingFun N p t ψ₁ x| ≤
      (8 * p) * (‖∇ (ψ₂ : _ → ℝ) x‖ ^ (p - 1) + ‖∇ (ψ₁ : _ → ℝ) x‖ ^ (p - 1)) *
        ‖∇ ((ψ₂ - ψ₁ : WeightedC1ZeroSpace N p) : _ → ℝ) x‖ := by
  have hdiff := abs_norm_rpow_linearized_diff_le hp1 hp_hi
    (∇ (radialModel N p t) x) (∇ (ψ₂ : _ → ℝ) x) (∇ (ψ₁ : _ → ℝ) x)
  rw [← WeightedC1ZeroSpace.gradient_sub_of_mem_puncturedBall ψ₂ ψ₁ hx] at hdiff
  refine (le_of_eq ?_).trans hdiff
  rw [remainderForcingFun_def, remainderForcingFun_def]
  exact congrArg abs (by ring)

/-- General weighted `C⁰` difference bound for `remainderForcing`:
`‖remainderForcing N p t ψ₂ - remainderForcing N p t ψ₁‖ ≤`
`(8 * p) * (‖ψ₂‖ ^ (p - 1) + ‖ψ₁‖ ^ (p - 1)) * ‖ψ₂ - ψ₁‖`. -/
theorem norm_remainderForcing_sub_le {N : ℕ} {p t : ℝ} (hN : 3 ≤ N)
    (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p) (hp_hi : p < 2) (ht : 0 ≤ t)
    (ψ₁ ψ₂ : WeightedC1ZeroSpace N p) :
    ‖remainderForcing N p t ψ₂ - remainderForcing N p t ψ₁‖ ≤
      (8 * p) * (‖ψ₂‖ ^ (p - 1) + ‖ψ₁‖ ^ (p - 1)) * ‖ψ₂ - ψ₁‖ := by
  have hp1 : 1 < p := one_lt_p_of_div_lt hN hp_lo
  have hcoeff_nn : 0 ≤ (8 * p) * (‖ψ₂‖ ^ (p - 1) + ‖ψ₁‖ ^ (p - 1)) :=
    mul_nonneg (by linarith)
      (add_nonneg (Real.rpow_nonneg (WeightedC1ZeroSpace.norm_nonneg ψ₂) _)
        (Real.rpow_nonneg (WeightedC1ZeroSpace.norm_nonneg ψ₁) _))
  refine (WeightedC0Space.norm_le_iff
    (mul_nonneg hcoeff_nn (WeightedC1ZeroSpace.norm_nonneg _))).mpr fun x hx ↦ ?_
  have hr0 : 0 < ‖x‖ := norm_pos_iff.mpr (mem_puncturedBall_iff.mp hx).2
  rw [WeightedC0Space.sub_apply,
    remainderForcing_apply_of_mem_puncturedBall hN hp_lo hp_hi ht ψ₂ hx,
    remainderForcing_apply_of_mem_puncturedBall hN hp_lo hp_hi ht ψ₁ hx]
  calc ‖x‖ ^ (sigmaParam p + 2) * |remainderForcingFun N p t ψ₂ x - remainderForcingFun N p t ψ₁ x|
      ≤ ‖x‖ ^ (sigmaParam p + 2) * ((8 * p) *
          (‖∇ (ψ₂ : _ → ℝ) x‖ ^ (p - 1) + ‖∇ (ψ₁ : _ → ℝ) x‖ ^ (p - 1)) *
          ‖∇ ((ψ₂ - ψ₁ : WeightedC1ZeroSpace N p) : _ → ℝ) x‖) :=
        mul_le_mul_of_nonneg_left (abs_remainderForcingFun_sub_le hp1 hp_hi.le ψ₁ ψ₂ hx)
          (Real.rpow_nonneg hr0.le _)
    _ = (8 * p) * (‖x‖ ^ ((sigmaParam p + 1) * (p - 1)) * ‖∇ (ψ₂ : _ → ℝ) x‖ ^ (p - 1) +
          ‖x‖ ^ ((sigmaParam p + 1) * (p - 1)) * ‖∇ (ψ₁ : _ → ℝ) x‖ ^ (p - 1)) *
          (‖x‖ ^ (sigmaParam p + 1) * ‖∇ ((ψ₂ - ψ₁ : WeightedC1ZeroSpace N p) : _ → ℝ) x‖) := by
        rw [rpow_sigma_add_two_split hp1.ne' hr0]; ring
    _ ≤ (8 * p) * (‖ψ₂‖ ^ (p - 1) + ‖ψ₁‖ ^ (p - 1)) * ‖ψ₂ - ψ₁‖ :=
        mul_le_mul (mul_le_mul_of_nonneg_left
          (add_le_add (weighted_grad_rpow_sub_one_le hp1 ψ₂ hx)
            (weighted_grad_rpow_sub_one_le hp1 ψ₁ hx)) (by linarith))
          ((ψ₂ - ψ₁).weighted_grad_le_norm hx) (by positivity) hcoeff_nn

/-- Explicit ball Lipschitz bound on `remainderForcing`: for `‖ψ₁‖ ≤ R` and `‖ψ₂‖ ≤ R`,
`‖remainderForcing N p t ψ₂ - remainderForcing N p t ψ₁‖ ≤ (16 * p) * R ^ (p - 1) * ‖ψ₂ - ψ₁‖`. -/
theorem norm_remainderForcing_sub_le_of_norm_le {N : ℕ} {p t R : ℝ} (hN : 3 ≤ N)
    (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p) (hp_hi : p < 2) (ht : 0 ≤ t)
    {ψ₁ ψ₂ : WeightedC1ZeroSpace N p} (hψ₁ : ‖ψ₁‖ ≤ R) (hψ₂ : ‖ψ₂‖ ≤ R) :
    ‖remainderForcing N p t ψ₂ - remainderForcing N p t ψ₁‖ ≤
      (16 * p) * R ^ (p - 1) * ‖ψ₂ - ψ₁‖ := by
  have hp1 : 1 < p := one_lt_p_of_div_lt hN hp_lo
  have h₁ := Real.rpow_le_rpow (WeightedC1ZeroSpace.norm_nonneg ψ₁) hψ₁ (z := p - 1) (by linarith)
  have h₂ := Real.rpow_le_rpow (WeightedC1ZeroSpace.norm_nonneg ψ₂) hψ₂ (z := p - 1) (by linarith)
  exact (norm_remainderForcing_sub_le hN hp_lo hp_hi ht ψ₁ ψ₂).trans
    ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add h₂ h₁) (by linarith))
      (WeightedC1ZeroSpace.norm_nonneg _)).trans_eq (by ring))

/-- Existential Lipschitz bound on `remainderForcing` over balls of radius `R ∈ (0, 1)` in
`WeightedC1ZeroSpace N p`. -/
theorem exists_norm_remainderForcing_sub_le {N : ℕ} {p : ℝ} (hN : 3 ≤ N)
    (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p) (hp_hi : p < 2) :
    ∃ C > 0, ∀ R ∈ Set.Ioo (0 : ℝ) 1, ∀ t ≥ 0,
      ∀ ψ₁ ψ₂ : WeightedC1ZeroSpace N p, ‖ψ₁‖ ≤ R → ‖ψ₂‖ ≤ R →
        ‖remainderForcing N p t ψ₂ - remainderForcing N p t ψ₁‖ ≤
          C * (2 * R ^ (p - 1)) * ‖ψ₂ - ψ₁‖ := by
  have hp1 : 1 < p := one_lt_p_of_div_lt hN hp_lo
  exact ⟨8 * p, by linarith, fun _ _ _ ht _ _ hψ₁ hψ₂ ↦
    (norm_remainderForcing_sub_le_of_norm_le hN hp_lo hp_hi ht hψ₁ hψ₂).trans_eq (by ring)⟩

/-- Existential Lipschitz bound on `remainderForcing` for both components of
`contractionBall N p R` in `CoupledC1Space N p`. -/
theorem exists_norm_remainderForcing_sub_le_coupled {N : ℕ} {p : ℝ} (hN : 3 ≤ N)
    (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p) (hp_hi : p < 2) :
    ∃ C > 0, ∀ R ∈ Set.Ioo (0 : ℝ) 1, ∀ t ≥ 0,
      ∀ z₁ ∈ contractionBall N p R, ∀ z₂ ∈ contractionBall N p R,
        ‖remainderForcing N p t z₂.ofLp.2 - remainderForcing N p t z₁.ofLp.2‖ ≤
          C * (2 * R ^ (p - 1)) * ‖z₂ - z₁‖ ∧
        ‖remainderForcing N p t z₂.ofLp.1 - remainderForcing N p t z₁.ofLp.1‖ ≤
          C * (2 * R ^ (p - 1)) * ‖z₂ - z₁‖ := by
  obtain ⟨C, hC, hb⟩ := exists_norm_remainderForcing_sub_le hN hp_lo hp_hi
  exact ⟨C, hC, fun R hR t ht _ hz₁ _ hz₂ ↦ coupled_forcing_sub_le (remainderForcing N p t)
    (mul_nonneg hC.le (mul_nonneg (by norm_num) (Real.rpow_nonneg hR.1.le _)))
    (hb R hR t ht) hz₁ hz₂⟩

private lemma weighted_grad_radialModel_rpow_sub_one_eq {N : ℕ} {p t : ℝ} (hN : 3 ≤ N)
    (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p) (ht : 0 ≤ t)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ≠ 0) :
    ‖x‖ ^ ((sigmaParam p + 1) * (p - 1)) * ‖∇ (radialModel N p t) x‖ ^ (p - 1) =
      (t * ‖x‖ ^ (xiParam N p - 1) + betaParam N p)⁻¹ := by
  have hp1_ne : p - 1 ≠ 0 := (sub_pos.mpr (one_lt_p_of_div_lt hN hp_lo)).ne'
  set A := t * ‖x‖ ^ (xiParam N p - 1) + betaParam N p
  have hA_pos : 0 < A :=
    add_pos_of_nonneg_of_pos (mul_nonneg ht (Real.rpow_nonneg (norm_nonneg x) _))
      (betaParam_pos hN hp_lo)
  rw [Real.rpow_mul (norm_nonneg x),
    ← Real.mul_rpow (Real.rpow_nonneg (norm_nonneg x) _) (norm_nonneg _),
    rpow_mul_norm_gradient_radialModel hN hp_lo ht hx]
  change ((A ^ (1 / (p - 1)))⁻¹) ^ (p - 1) = A⁻¹
  rw [Real.inv_rpow (Real.rpow_nonneg hA_pos.le _), ← Real.rpow_mul hA_pos.le,
    one_div_mul_cancel hp1_ne, Real.rpow_one]

private lemma weighted_perturbationForcingFun_sub_pointwise {N : ℕ} {p t R : ℝ}
    (κ : EuclideanSpace ℝ (Fin N) → ℝ) (hN : 3 ≤ N) (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p)
    (hp_hi : p ≤ 2) (ht : 0 ≤ t) {ψ₁ ψ₂ : WeightedC1ZeroSpace N p} (hψ₁ : ‖ψ₁‖ ≤ R)
    (hψ₂ : ‖ψ₂‖ ≤ R) {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ puncturedBall N 1) :
    ‖x‖ ^ (sigmaParam p + 2) *
        |perturbationForcingFun N p t κ ψ₂ x - perturbationForcingFun N p t κ ψ₁ x| ≤
      ((2 * p) * |κ x| * ((t * ‖x‖ ^ (xiParam N p - 1) + betaParam N p)⁻¹ + 2 * R ^ (p - 1))) *
        ‖ψ₂ - ψ₁‖ := by
  have hp1 : 1 < p := one_lt_p_of_div_lt hN hp_lo
  have hr0 : 0 < ‖x‖ := norm_pos_iff.mpr (mem_puncturedBall_iff.mp hx).2
  have hpow := abs_norm_rpow_add_sub_le hp1 hp_hi
    (∇ (radialModel N p t) x) (∇ (ψ₂ : _ → ℝ) x) (∇ (ψ₁ : _ → ℝ) x)
  rw [← WeightedC1ZeroSpace.gradient_sub_of_mem_puncturedBall ψ₂ ψ₁ hx] at hpow
  have hψ₁_r := (weighted_grad_rpow_sub_one_le hp1 ψ₁ hx).trans
    (Real.rpow_le_rpow (WeightedC1ZeroSpace.norm_nonneg ψ₁) hψ₁ (by linarith))
  have hψ₂_r := (weighted_grad_rpow_sub_one_le hp1 ψ₂ hx).trans
    (Real.rpow_le_rpow (WeightedC1ZeroSpace.norm_nonneg ψ₂) hψ₂ (by linarith))
  have hw_id :=
    weighted_grad_radialModel_rpow_sub_one_eq hN hp_lo ht (mem_puncturedBall_iff.mp hx).2
  have hβ_pos : 0 < (t * ‖x‖ ^ (xiParam N p - 1) + betaParam N p)⁻¹ :=
    inv_pos.mpr (add_pos_of_nonneg_of_pos (mul_nonneg ht (Real.rpow_nonneg hr0.le _))
      (betaParam_pos hN hp_lo))
  have hRp1 : 0 ≤ R ^ (p - 1) :=
    Real.rpow_nonneg ((WeightedC1ZeroSpace.norm_nonneg ψ₁).trans hψ₁) _
  rw [perturbationForcingFun_def, perturbationForcingFun_def, ← mul_sub, abs_mul]
  calc ‖x‖ ^ (sigmaParam p + 2) *
        (|κ x| * |‖∇ (radialModel N p t) x + ∇ (ψ₂ : _ → ℝ) x‖ ^ p -
          ‖∇ (radialModel N p t) x + ∇ (ψ₁ : _ → ℝ) x‖ ^ p|)
      ≤ ‖x‖ ^ (sigmaParam p + 2) *
          (|κ x| * ((2 * p) *
            (‖∇ (radialModel N p t) x‖ ^ (p - 1) + ‖∇ (ψ₂ : _ → ℝ) x‖ ^ (p - 1) +
              ‖∇ (ψ₁ : _ → ℝ) x‖ ^ (p - 1)) *
            ‖∇ ((ψ₂ - ψ₁ : WeightedC1ZeroSpace N p) : _ → ℝ) x‖)) := by gcongr
    _ = ((2 * p) * |κ x| *
          ((t * ‖x‖ ^ (xiParam N p - 1) + betaParam N p)⁻¹ +
            ‖x‖ ^ ((sigmaParam p + 1) * (p - 1)) * ‖∇ (ψ₂ : _ → ℝ) x‖ ^ (p - 1) +
            ‖x‖ ^ ((sigmaParam p + 1) * (p - 1)) * ‖∇ (ψ₁ : _ → ℝ) x‖ ^ (p - 1))) *
          (‖x‖ ^ (sigmaParam p + 1) *
            ‖∇ ((ψ₂ - ψ₁ : WeightedC1ZeroSpace N p) : _ → ℝ) x‖) := by
        rw [rpow_sigma_add_two_split hp1.ne' hr0, ← hw_id]; ring
    _ ≤ ((2 * p) * |κ x| * ((t * ‖x‖ ^ (xiParam N p - 1) + betaParam N p)⁻¹ + 2 * R ^ (p - 1))) *
          ‖ψ₂ - ψ₁‖ :=
        mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
          ((ψ₂ - ψ₁).weighted_grad_le_norm hx) (by positivity) (by positivity)

/-- Weighted `C⁰` difference bound on `perturbationForcing` with small-ball/annulus splitting at
`δ ∈ (0, 1)`. -/
theorem exists_norm_perturbationForcing_sub_le {N : ℕ} {p : ℝ}
    {κ : EuclideanSpace ℝ (Fin N) → ℝ} (hN : 3 ≤ N) (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p)
    (hp_hi : p < 2) (hκ : ContinuousOn κ (Metric.closedBall 0 1)) :
    ∃ C > 0, ∀ R ∈ Set.Ioo (0 : ℝ) 1, ∀ δ ∈ Set.Ioo (0 : ℝ) 1, ∀ t > 0,
      ∀ ψ₁ ψ₂ : WeightedC1ZeroSpace N p, ‖ψ₁‖ ≤ R → ‖ψ₂‖ ≤ R →
        ‖perturbationForcing N p t κ ψ₂ - perturbationForcing N p t κ ψ₁‖ ≤
          C * (R ^ (p - 1) + sSup ((fun z ↦ |κ z|) '' Metric.ball 0 δ) +
            1 / (t * δ ^ (xiParam N p - 1))) * ‖ψ₂ - ψ₁‖ := by
  have hp1 : 1 < p := one_lt_p_of_div_lt hN hp_lo
  have hβ : 0 < betaParam N p := betaParam_pos hN hp_lo
  have hβ_inv : 0 < (betaParam N p)⁻¹ := inv_pos.mpr hβ
  have hxi1 : 0 < xiParam N p - 1 := xiParam_sub_one_pos hN hp_lo
  set Mκ := sSup ((fun z ↦ |κ z|) '' Metric.closedBall 0 1)
  have hMκ : 0 ≤ Mκ := sSup_closedBall_nonneg hκ
  set C := (2 * p) * (2 * Mκ + (betaParam N p)⁻¹ + 1)
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun R hR δ hδ t ht ψ₁ ψ₂ hψ₁ hψ₂ ↦ ?_⟩
  set Sδ := sSup ((fun z ↦ |κ z|) '' Metric.ball 0 δ)
  set Uδ := 1 / (t * δ ^ (xiParam N p - 1))
  have hSδ : 0 ≤ Sδ := sSup_abs_ball_zero_nonneg hκ hδ.1 hδ.2.le
  have hUδ : 0 ≤ Uδ := one_div_nonneg.mpr (mul_nonneg ht.le (Real.rpow_nonneg hδ.1.le _))
  have hRp1 : 0 ≤ R ^ (p - 1) := Real.rpow_nonneg hR.1.le (p - 1)
  refine (WeightedC0Space.norm_le_iff
    (mul_nonneg (by positivity) (WeightedC1ZeroSpace.norm_nonneg _))).mpr fun x hx ↦ ?_
  rw [WeightedC0Space.sub_apply,
    perturbationForcing_apply_of_mem_puncturedBall hN hp_lo hp_hi ht.le hκ ψ₂ hx,
    perturbationForcing_apply_of_mem_puncturedBall hN hp_lo hp_hi ht.le hκ ψ₁ hx]
  have hpt := weighted_perturbationForcingFun_sub_pointwise κ hN hp_lo hp_hi.le ht.le hψ₁ hψ₂ hx
  have hκx_le : |κ x| ≤ Mκ := abs_le_sSup_closedBall hκ (puncturedBall_one_subset_closedBall N hx)
  have hA_pos : 0 < t * ‖x‖ ^ (xiParam N p - 1) + betaParam N p :=
    add_pos_of_nonneg_of_pos (mul_nonneg ht.le (Real.rpow_nonneg (norm_nonneg x) _)) hβ
  have hsplit := abs_mul_le_ball_annulus_split hκ hδ (a := 2 * p)
    (W := (t * ‖x‖ ^ (xiParam N p - 1) + betaParam N p)⁻¹) (B := (betaParam N p)⁻¹)
    (T := Uδ) (C := C) (by linarith) (inv_pos.mpr hA_pos).le hUδ hC_pos.le hx
    (inv_anti₀ hβ (le_add_of_nonneg_left (mul_nonneg ht.le (Real.rpow_nonneg (norm_nonneg x) _))))
    (fun hδx ↦ by
      rw [← one_div]
      exact one_div_le_one_div_of_le (mul_pos ht (Real.rpow_pos_of_pos hδ.1 _))
        ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hδ.1.le hδx hxi1.le) ht.le).trans
          (le_add_of_nonneg_right hβ.le)))
    (by dsimp [C]; nlinarith) (by dsimp [C]; nlinarith)
  have hR_part : (2 * p) * |κ x| * (2 * R ^ (p - 1)) ≤ C * R ^ (p - 1) := by
    have hκC : (2 * p) * |κ x| * 2 ≤ C := by dsimp [C]; nlinarith
    exact (by ring : (2 * p) * |κ x| * (2 * R ^ (p - 1)) = ((2 * p) * |κ x| * 2) * R ^ (p - 1)) ▸
      mul_le_mul_of_nonneg_right hκC hRp1
  exact hpt.trans
    (mul_le_mul_of_nonneg_right (by linarith) (WeightedC1ZeroSpace.norm_nonneg _))

/-- Existential Lipschitz bound on `perturbationForcing` for both components of
`contractionBall N p R` in `CoupledC1Space N p`. -/
theorem exists_norm_perturbationForcing_sub_le_coupled {N : ℕ} {p : ℝ}
    {κ : EuclideanSpace ℝ (Fin N) → ℝ} (hN : 3 ≤ N) (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p)
    (hp_hi : p < 2) (hκ : ContinuousOn κ (Metric.closedBall 0 1)) :
    ∃ C > 0, ∀ R ∈ Set.Ioo (0 : ℝ) 1, ∀ δ ∈ Set.Ioo (0 : ℝ) 1, ∀ t > 0,
      ∀ z₁ ∈ contractionBall N p R, ∀ z₂ ∈ contractionBall N p R,
        ‖perturbationForcing N p t κ z₂.ofLp.2 -
            perturbationForcing N p t κ z₁.ofLp.2‖ ≤
          C * (sSup ((fun z ↦ |κ z|) '' Metric.ball 0 δ) + 2 * R ^ (p - 1) +
            1 / (t * δ ^ (xiParam N p - 1))) * ‖z₂ - z₁‖ ∧
        ‖perturbationForcing N p t κ z₂.ofLp.1 -
            perturbationForcing N p t κ z₁.ofLp.1‖ ≤
          C * (sSup ((fun z ↦ |κ z|) '' Metric.ball 0 δ) + 2 * R ^ (p - 1) +
            1 / (t * δ ^ (xiParam N p - 1))) * ‖z₂ - z₁‖ := by
  obtain ⟨C, hC, hb⟩ := exists_norm_perturbationForcing_sub_le hN hp_lo hp_hi hκ
  refine ⟨C, hC, fun R hR δ hδ t ht z₁ hz₁ z₂ hz₂ ↦ ?_⟩
  have hSδ := sSup_abs_ball_zero_nonneg hκ hδ.1 hδ.2.le
  have hUδ : 0 ≤ 1 / (t * δ ^ (xiParam N p - 1)) :=
    one_div_nonneg.mpr (mul_nonneg ht.le (Real.rpow_nonneg hδ.1.le _))
  have hRp1 : 0 ≤ R ^ (p - 1) := Real.rpow_nonneg hR.1.le (p - 1)
  refine coupled_forcing_sub_le (perturbationForcing N p t κ) (by positivity)
    (fun ψ₁ ψ₂ h₁ h₂ ↦ (hb R hR δ hδ t ht ψ₁ ψ₂ h₁ h₂).trans ?_) hz₁ hz₂
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hC.le)
    (WeightedC1ZeroSpace.norm_nonneg _)

/-- Combined weighted `C⁰` difference bound on `totalForcing` over balls of radius `R ∈ (0, 1)` in
`WeightedC1ZeroSpace N p`. -/
theorem exists_norm_totalForcing_sub_le {N : ℕ} {p : ℝ}
    {κ : EuclideanSpace ℝ (Fin N) → ℝ} (hN : 3 ≤ N) (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p)
    (hp_hi : p < 2) (hκ : ContinuousOn κ (Metric.closedBall 0 1)) :
    ∃ C > 0, ∀ R ∈ Set.Ioo (0 : ℝ) 1, ∀ δ ∈ Set.Ioo (0 : ℝ) 1, ∀ t > 0,
      ∀ ψ₁ ψ₂ : WeightedC1ZeroSpace N p, ‖ψ₁‖ ≤ R → ‖ψ₂‖ ≤ R →
        ‖totalForcing N p t κ ψ₂ - totalForcing N p t κ ψ₁‖ ≤
          C * (R ^ (p - 1) + sSup ((fun z ↦ |κ z|) '' Metric.ball 0 δ) +
            1 / (t * δ ^ (xiParam N p - 1))) * ‖ψ₂ - ψ₁‖ := by
  have hp1 : 1 < p := one_lt_p_of_div_lt hN hp_lo
  obtain ⟨C₁, hC₁, hpert⟩ := exists_norm_perturbationForcing_sub_le hN hp_lo hp_hi hκ
  refine ⟨C₁ + 16 * p, by linarith, fun R hR δ hδ t ht ψ₁ ψ₂ hψ₁ hψ₂ ↦ ?_⟩
  set Sδ := sSup ((fun z ↦ |κ z|) '' Metric.ball 0 δ)
  set Uδ := 1 / (t * δ ^ (xiParam N p - 1))
  have hSδ : 0 ≤ Sδ := sSup_abs_ball_zero_nonneg hκ hδ.1 hδ.2.le
  have hUδ : 0 ≤ Uδ := one_div_nonneg.mpr (mul_nonneg ht.le (Real.rpow_nonneg hδ.1.le _))
  have hsub_eq : totalForcing N p t κ ψ₂ - totalForcing N p t κ ψ₁ =
      (perturbationForcing N p t κ ψ₂ - perturbationForcing N p t κ ψ₁) +
        (remainderForcing N p t ψ₂ - remainderForcing N p t ψ₁) := by
    rw [totalForcing_def, totalForcing_def]; abel
  rw [hsub_eq]
  exact (norm_add_le _ _).trans ((add_le_add (hpert R hR δ hδ t ht ψ₁ ψ₂ hψ₁ hψ₂)
    (norm_remainderForcing_sub_le_of_norm_le hN hp_lo hp_hi ht.le hψ₁ hψ₂)).trans
    ((by ring : C₁ * (R ^ (p - 1) + Sδ + Uδ) * ‖ψ₂ - ψ₁‖ + (16 * p) * R ^ (p - 1) * ‖ψ₂ - ψ₁‖ =
      (C₁ * (R ^ (p - 1) + Sδ + Uδ) + (16 * p) * R ^ (p - 1)) * ‖ψ₂ - ψ₁‖).trans_le
      (mul_le_mul_of_nonneg_right (by nlinarith) (WeightedC1ZeroSpace.norm_nonneg _))))

/-- Combined weighted `C⁰` difference bound on `totalForcing` for both components of
`contractionBall N p R` in `CoupledC1Space N p`. -/
theorem exists_norm_totalForcing_sub_le_coupled {N : ℕ} {p : ℝ}
    {κ : EuclideanSpace ℝ (Fin N) → ℝ} (hN : 3 ≤ N) (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p)
    (hp_hi : p < 2) (hκ : ContinuousOn κ (Metric.closedBall 0 1)) :
    ∃ C > 0, ∀ R ∈ Set.Ioo (0 : ℝ) 1, ∀ δ ∈ Set.Ioo (0 : ℝ) 1, ∀ t > 0,
      ∀ z₁ ∈ contractionBall N p R, ∀ z₂ ∈ contractionBall N p R,
        ‖totalForcing N p t κ z₂.ofLp.2 - totalForcing N p t κ z₁.ofLp.2‖ ≤
          C * (R ^ (p - 1) + sSup ((fun z ↦ |κ z|) '' Metric.ball 0 δ) +
            1 / (t * δ ^ (xiParam N p - 1))) * ‖z₂ - z₁‖ ∧
        ‖totalForcing N p t κ z₂.ofLp.1 - totalForcing N p t κ z₁.ofLp.1‖ ≤
          C * (R ^ (p - 1) + sSup ((fun z ↦ |κ z|) '' Metric.ball 0 δ) +
            1 / (t * δ ^ (xiParam N p - 1))) * ‖z₂ - z₁‖ := by
  obtain ⟨C, hC, hb⟩ := exists_norm_totalForcing_sub_le hN hp_lo hp_hi hκ
  refine ⟨C, hC, fun R hR δ hδ t ht z₁ hz₁ z₂ hz₂ ↦ ?_⟩
  have hSδ := sSup_abs_ball_zero_nonneg hκ hδ.1 hδ.2.le
  have hUδ : 0 ≤ 1 / (t * δ ^ (xiParam N p - 1)) :=
    one_div_nonneg.mpr (mul_nonneg ht.le (Real.rpow_nonneg hδ.1.le _))
  have hRp1 : 0 ≤ R ^ (p - 1) := Real.rpow_nonneg hR.1.le (p - 1)
  exact coupled_forcing_sub_le (totalForcing N p t κ) (by positivity)
    (hb R hR δ hδ t ht) hz₁ hz₂

/-! ### 4. Reduction of the Nonlinear Singular System to the Linearized Fixed Point -/

private lemma gradient_radialModel_add_of_mem_puncturedBall {N : ℕ} {p t : ℝ} (hN : 3 ≤ N)
    (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p) (ht : 0 ≤ t) (ζ : WeightedC1ZeroSpace N p)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ puncturedBall N 1) :
    ∇ (fun y ↦ radialModel N p t y + ζ y) x =
      ∇ (radialModel N p t) x + ∇ (ζ : EuclideanSpace ℝ (Fin N) → ℝ) x := by
  have hdw : DifferentiableAt ℝ (radialModel N p t) x :=
    (((contDiffOn_radialModel hN hp_lo ht).of_le one_le_two).differentiableOn
      one_ne_zero).differentiableAt ((isOpen_puncturedBall N 1).mem_nhds hx)
  have hdζ : DifferentiableAt ℝ (ζ : EuclideanSpace ℝ (Fin N) → ℝ) x :=
    ζ.differentiableAt_of_mem_puncturedBall hx
  change ∇ (radialModel N p t + (ζ : EuclideanSpace ℝ (Fin N) → ℝ)) x = _
  simp [gradient, fderiv_add hdw hdζ]

private lemma solvesNegLaplacianOn_radialModel_add {N : ℕ} {p t : ℝ}
    {κ : EuclideanSpace ℝ (Fin N) → ℝ} (hN : 3 ≤ N) (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p)
    (hp_hi : p < 2) (ht : 0 ≤ t) (hκ : ContinuousOn κ (Metric.closedBall 0 1))
    (φ ψ : WeightedC1ZeroSpace N p)
    (hφ_eq : solvesNegLaplacianOn (puncturedBallOpens N 1) φ
      (fun x ↦ totalForcing N p t κ ψ x + p * ‖∇ (radialModel N p t) x‖ ^ (p - 2) *
        ⟪∇ (radialModel N p t) x, ∇ (ψ : _ → ℝ) x⟫_ℝ)) :
    solvesNegLaplacianOn (puncturedBallOpens N 1) (fun x ↦ radialModel N p t x + φ x)
      (fun x ↦ (1 + κ x) * ‖∇ (fun y ↦ radialModel N p t y + ψ y) x‖ ^ p) := by
  refine (solvesNegLaplacianOn_congr (Set.eqOn_refl _ _) fun x hx ↦ ?_).mp
    (solvesNegLaplacianOn_add (radialModel_solves_scalar_pde hN hp_lo ht) hφ_eq)
  have hx_pb : x ∈ puncturedBall N 1 := mem_puncturedBall_iff.mpr (mem_puncturedBallOpens_iff.mp hx)
  dsimp only [Pi.add_apply]
  rw [totalForcing_apply_of_mem_puncturedBall hN hp_lo hp_hi ht hκ ψ hx_pb,
    perturbationForcingFun_def, remainderForcingFun_def,
    gradient_radialModel_add_of_mem_puncturedBall hN hp_lo ht ψ hx_pb]
  ring

/-- If `(φ, ψ)` in `WeightedC1ZeroSpace N p` solves the coupled linearized system around
`w_t = radialModel N p t` with right-hand sides `totalForcing N p t κ₁ ψ` and
`totalForcing N p t κ₂ φ`, then `(w_t + φ, w_t + ψ)` solves the nonlinear singular system
`solvesMainSystem N p κ₁ κ₂`. -/
theorem solvesMainSystem_of_solvesLinearSystem_totalForcing {N : ℕ} {p t : ℝ}
    {κ₁ κ₂ : EuclideanSpace ℝ (Fin N) → ℝ} (hN : 3 ≤ N) (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p)
    (hp_hi : p < 2) (ht : 0 ≤ t) (hκ₁ : ContinuousOn κ₁ (Metric.closedBall 0 1))
    (hκ₂ : ContinuousOn κ₂ (Metric.closedBall 0 1)) {φ ψ : WeightedC1ZeroSpace N p}
    (hlin : solvesLinearSystem N p t φ ψ (totalForcing N p t κ₁ ψ) (totalForcing N p t κ₂ φ)) :
    solvesMainSystem N p κ₁ κ₂
      (fun x ↦ radialModel N p t x + φ x) (fun x ↦ radialModel N p t x + ψ x) := by
  obtain ⟨hφ_eq, hψ_eq, hφ_cont, hψ_cont, hφ_bdry, hψ_bdry⟩ :=
    (solvesLinearSystem_def N p t φ ψ _ _).mp hlin
  have hw_cont := continuousOn_radialModel_puncturedClosedBall hN hp_lo ht
  rw [solvesMainSystem_def]
  exact ⟨solvesNegLaplacianOn_radialModel_add hN hp_lo hp_hi ht hκ₁ φ ψ hφ_eq,
    solvesNegLaplacianOn_radialModel_add hN hp_lo hp_hi ht hκ₂ ψ φ hψ_eq,
    hw_cont.add hφ_cont, hw_cont.add hψ_cont,
    fun x hx ↦ by rw [radialModel_eq_zero_of_mem_sphere hx, hφ_bdry x hx, add_zero],
    fun x hx ↦ by rw [radialModel_eq_zero_of_mem_sphere hx, hψ_bdry x hx, add_zero]⟩

end Papers.arxiv_2503_09818
