module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayantan Choudhury, Nicolas Loizou,
   "Extragradient Method for $(L_0, L_1)$-Lipschitz Root-finding Problems", arXiv:2510.22421,
   https://arxiv.org/abs/2510.22421v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2510_22421/README.md.
-/

public import PaperLib.Optimization.MonotoneEquation.DiscreteRate
public import Papers.arxiv_2510_22421.Defs

import Papers.arxiv_2510_22421.OneStep
import Papers.arxiv_2510_22421.PropEquiv

/-!
# Local Weak Minty Convergence Guarantees (Theorems 3.8–3.9, `arXiv:2510.22421`)

Formalizes Section 3.3
and Appendix D.4 of Sayantan Choudhury and Nicolas Loizou, *Extragradient Method for
$(L_0, L_1)$-Lipschitz Root-finding Problems* (`arXiv:2510.22421`).

## Main declarations

- **Theorem 3.8 (`\label{theorem:weak_minty_alpha1}`, `\eqref{eq:monotone_asymmetric}`)**:
  `Papers.arxiv_2510_22421.weakMinty_alpha1_rate`.
- **Repaired Theorem 3.9**:
  `Papers.arxiv_2510_22421.weakMinty_alpha01_rate_repaired` (in terms of
  `repairedMono01Denom` and `repairedWeakMinty01Delta`) and
  `Papers.arxiv_2510_22421.weakMinty_alpha01_rate` (expanded `8 * √2 * (...)` form).

## Source correspondence

- Theorem 3.8 (`\label{theorem:weak_minty_alpha1}`, Eqs. `\eqref{eq:restriction_rho}` and
  `\eqref{eq:monotone_asymmetric}`): `weakMinty_alpha1_rate`.
- Theorem 3.9 (`\label{theorem:weak_minty_alpha01}`, Eq. `\eqref{eq:restriction_rho_alpha}`):
  `weakMinty_alpha01_rate_repaired`, `weakMinty_alpha01_rate`.

## Formalization Notes

See `README.md#formalization-notes` and `WeakMinty01Disproof.lean`:
In Theorem 3.9, `\eqref{eq:restriction_rho_alpha}` and the displayed convergence numerator omit the
factor `α` inside `2 ^ (-3 * α / 2)` (writing `2 ^ (-3 / 2)`), and the convergence numerator
omits the factor `2 * √2` from the step-size denominator (`4 * (...)` vs `8 * √2 * (...)`).
`weakMinty_alpha01_rate` proves the repaired inequality for all `α ∈ (0, 1)`, and
`weakMinty_alpha01_literal_disproof` in `WeakMinty01Disproof.lean` exhibits a concrete
counterexample to the literal displayed bound.
-/

@[expose] public section

namespace Papers.arxiv_2510_22421

open scoped InnerProductSpace

section WeakMintyRates

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma pos_of_mul_exp_eq_one {ν : ℝ} (h : ν * Real.exp ν = 1) : 0 < ν := by
  by_contra hle
  push Not at hle
  have hle0 : ν * Real.exp ν ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle (Real.exp_pos ν).le
  linarith

private lemma two_mul_sqrt_two_mul_rpow_neg_three_half (α : ℝ) :
    2 * Real.sqrt 2 * (2 : ℝ) ^ (-3 * α / 2) = (2 : ℝ) ^ (3 * (1 - α) / 2) := by
  have h1 : 2 * Real.sqrt 2 = (2 : ℝ) ^ (3 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    calc (2 : ℝ) * (2 : ℝ) ^ (1 / 2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (1 / 2 : ℝ) := by
          rw [Real.rpow_one]
      _ = (2 : ℝ) ^ (1 + 1 / 2 : ℝ) := (Real.rpow_add two_pos _ _).symm
      _ = (2 : ℝ) ^ (3 / 2 : ℝ) := by norm_num
  rw [h1, ← Real.rpow_add two_pos]
  congr 1
  ring

private lemma repairedMono01Denom_eq_expanded (α L₀ L₁ d : ℝ) :
    repairedMono01Denom α L₀ L₁ d =
      2 * Real.sqrt 2 * (propK0 α L₀ +
        (propK1 α L₁ + (2 : ℝ) ^ (-3 * α / 2) * propK2 α L₁ ^ (1 - α)) *
          alphaNormBound α L₀ L₁ d) := by
  rw [repairedMono01Denom_def]
  calc 2 * Real.sqrt 2 * propK0 α L₀ +
        (2 * Real.sqrt 2 * propK1 α L₁ + (2 : ℝ) ^ (3 * (1 - α) / 2) * propK2 α L₁ ^ (1 - α)) *
          alphaNormBound α L₀ L₁ d
      = 2 * Real.sqrt 2 * propK0 α L₀ +
          (2 * Real.sqrt 2 * propK1 α L₁ +
            (2 * Real.sqrt 2 * (2 : ℝ) ^ (-3 * α / 2)) * propK2 α L₁ ^ (1 - α)) *
            alphaNormBound α L₀ L₁ d := by
        rw [two_mul_sqrt_two_mul_rpow_neg_three_half]
    _ = 2 * Real.sqrt 2 * (propK0 α L₀ +
          (propK1 α L₁ + (2 : ℝ) ^ (-3 * α / 2) * propK2 α L₁ ^ (1 - α)) *
            alphaNormBound α L₀ L₁ d) := by ring

/-- **Theorem 3.8 (`\label{theorem:weak_minty_alpha1}`, Eqs. `\eqref{eq:restriction_rho}` and
`\eqref{eq:monotone_asymmetric}`)**: if `F : E → E` is `ρ`-weak Minty around a root `F xStar = 0`
and `1`-symmetric `(L₀, L₁)`-Lipschitz, `ν * exp ν = 1`, and
`Δ₁ = ν / (L₀ * (1 + L₁ * ‖x₀ - xStar‖ * exp(L₁ * ‖x₀ - xStar‖))) - 4 * ρ > 0`, then
extragradient with `γ_k = ν / (L₀ + L₁ ‖F x_k‖)` and `ω_k = γ_k / 2` satisfies
`min_{0 ≤ k ≤ K} ‖F x̂_k‖² ≤ 4 L₀ (1 + L₁ exp(L₁ ‖x₀ - xStar‖) ‖x₀ - xStar‖) ‖x₀ - xStar‖² /`
`(ν Δ₁ (K + 1))`. -/
theorem weakMinty_alpha1_rate {L₀ L₁ ν ρ : ℝ} {F : E → E}
    (hF : IsAlphaSymL0L1 1 L₀ L₁ F) {xStar : E} (hxStar : F xStar = 0)
    (hwm : IsWeakMinty ρ xStar F) (hnu_eq : ν * Real.exp ν = 1) (x₀ : E) (K : ℕ)
    (hΔ₁ : 0 < ν / (L₀ * (1 + L₁ * ‖x₀ - xStar‖ * Real.exp (L₁ * ‖x₀ - xStar‖))) - 4 * ρ) :
    let γ : E → ℝ := stepAlpha1 F ν L₀ L₁
    let ω : E → ℝ := fun y ↦ γ y / 2
    let xHat : ℕ → E := extragradientMidIter F γ ω x₀
    let Δ₁ : ℝ := ν / (L₀ * (1 + L₁ * ‖x₀ - xStar‖ * Real.exp (L₁ * ‖x₀ - xStar‖))) - 4 * ρ
    MonotoneEquation.minPrefixVal (fun k ↦ ‖F (xHat k)‖ ^ 2) K ≤
      4 * L₀ * (1 + L₁ * Real.exp (L₁ * ‖x₀ - xStar‖) * ‖x₀ - xStar‖) * ‖x₀ - xStar‖ ^ 2 /
        (ν * Δ₁ * ((K + 1 : ℕ) : ℝ)) := by
  intro γ ω xHat Δ₁
  let x : ℕ → E := extragradientIter F γ ω x₀
  have hν : 0 < ν := pos_of_mul_exp_eq_one hnu_eq
  have hL₀_nn : 0 ≤ L₀ := hF.L₀_nonneg
  have hL₁_nn : 0 ≤ L₁ := hF.L₁_nonneg
  have hρ_nn : 0 ≤ ρ := hwm.1
  have hL₀ : 0 < L₀ := by
    rcases eq_or_lt_of_le hL₀_nn with h0 | hpos
    · exfalso
      rw [← h0, zero_mul, div_zero] at hΔ₁
      linarith
    · exact hpos
  set ζ : ℝ := ν / (L₀ * (1 + L₁ * ‖x₀ - xStar‖ * Real.exp (L₁ * ‖x₀ - xStar‖)))
  have hA_pos : 0 < 1 + L₁ * ‖x₀ - xStar‖ * Real.exp (L₁ * ‖x₀ - xStar‖) := by positivity
  have hζ_pos : 0 < ζ := div_pos hν (mul_pos hL₀ hA_pos)
  have hΔ_eq : Δ₁ = ζ - 4 * ρ := rfl
  have hΔ_pos : 0 < Δ₁ := hΔ₁
  have hnu_sq : ν ^ 2 * Real.exp (2 * ν) = 1 := by
    calc ν ^ 2 * Real.exp (2 * ν) = (ν * Real.exp ν) ^ 2 := by
          rw [mul_pow, ← Real.exp_nat_mul]; norm_num
      _ = 1 ^ 2 := by rw [hnu_eq]
      _ = 1 := one_pow 2
  have hstep_of_le : ∀ y : E, ‖y - xStar‖ ≤ ‖x₀ - xStar‖ →
      ζ ≤ γ y ∧
        ‖extragradientStep F (γ y) (γ y / 2) y - xStar‖ ^ 2 ≤
          ‖y - xStar‖ ^ 2 - (ζ * Δ₁ / 4) * ‖F (extragradientMid F (γ y) y)‖ ^ 2 := by
    intro y hy
    have hFy : ‖F y‖ ≤ L₀ * Real.exp (L₁ * ‖x₀ - xStar‖) * ‖x₀ - xStar‖ := by
      have h1 := hF.norm_sub_le_exp xStar y
      rw [hxStar, zero_sub, norm_neg, norm_zero, mul_zero, add_zero, norm_sub_rev] at h1
      have hexp : Real.exp (L₁ * ‖y - xStar‖) ≤ Real.exp (L₁ * ‖x₀ - xStar‖) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hy hL₁_nn)
      calc ‖F y‖ ≤ L₀ * Real.exp (L₁ * ‖y - xStar‖) * ‖y - xStar‖ := h1
        _ ≤ L₀ * Real.exp (L₁ * ‖x₀ - xStar‖) * ‖x₀ - xStar‖ := by gcongr
    have hden_pos : 0 < L₀ + L₁ * ‖F y‖ := by positivity
    have hγ_pos : 0 < γ y := by dsimp only [γ]; rw [stepAlpha1_apply]; exact div_pos hν hden_pos
    have hγ_ge : ζ ≤ γ y := by
      dsimp only [γ, ζ]
      rw [stepAlpha1_apply]
      refine div_le_div_of_nonneg_left hν.le hden_pos ?_
      have hden : L₀ + L₁ * ‖F y‖ ≤
          L₀ + L₁ * (L₀ * Real.exp (L₁ * ‖x₀ - xStar‖) * ‖x₀ - xStar‖) := by gcongr
      exact hden.trans_eq (by ring)
    have h1 := extragradient_weakMinty_oneStep hwm y (γ y) hγ_pos.le
    have h2 := stepAlpha1_sq_norm_sub_le hF hν.le y
    rw [hnu_sq] at h2
    simp only [mul_one] at h2
    have hquad_nn :
        0 ≤ (γ y ^ 2 / 2) * (‖F y‖ ^ 2 - ‖F y - F (extragradientMid F (γ y) y)‖ ^ 2) := by
      linarith
    have hcoeff_ge : ζ * Δ₁ / 4 ≤ (γ y / 4) * (γ y - 4 * ρ) := by
      have hsub_ge : Δ₁ ≤ γ y - 4 * ρ := by linarith [hΔ_eq]
      nlinarith
    have hterm_ge : (ζ * Δ₁ / 4) * ‖F (extragradientMid F (γ y) y)‖ ^ 2 ≤
        (γ y / 4) * (γ y - 4 * ρ) * ‖F (extragradientMid F (γ y) y)‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hcoeff_ge (sq_nonneg _)
    exact ⟨hγ_ge, by linarith⟩
  have hmono_dist : ∀ m : ℕ, ‖x m - xStar‖ ≤ ‖x₀ - xStar‖ := by
    intro m
    induction m with
    | zero => exact le_rfl
    | succ j ih =>
      have hj := (hstep_of_le (x j) ih).2
      have hnn : 0 ≤ (ζ * Δ₁ / 4) * ‖F (extragradientMid F (γ (x j)) (x j))‖ ^ 2 := by
        positivity
      have hsq : ‖x (j + 1) - xStar‖ ^ 2 ≤ ‖x j - xStar‖ ^ 2 := by
        change ‖extragradientStep F (γ (x j)) (γ (x j) / 2) (x j) - xStar‖ ^ 2 ≤
          ‖x j - xStar‖ ^ 2
        linarith
      exact ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq).trans ih
  have htel : ∀ m : ℕ,
      ∑ k ∈ Finset.range (m + 1), (ζ * Δ₁ / 4) * ‖F (xHat k)‖ ^ 2 + ‖x (m + 1) - xStar‖ ^ 2 ≤
        ‖x₀ - xStar‖ ^ 2 := by
    intro m
    induction m with
    | zero =>
      have h0 := (hstep_of_le (x 0) (hmono_dist 0)).2
      rw [zero_add, Finset.sum_range_one]
      have hx0 : x 0 = x₀ := rfl
      have hx1 : extragradientStep F (γ (x 0)) (γ (x 0) / 2) (x 0) = x 1 := rfl
      have hxh0 : extragradientMid F (γ (x 0)) (x 0) = xHat 0 := rfl
      rw [hx1, hxh0] at h0
      rw [hx0] at h0
      linarith [h0]
    | succ j ih =>
      rw [Finset.sum_range_succ]
      have hj1 := (hstep_of_le (x (j + 1)) (hmono_dist (j + 1))).2
      have hnext : extragradientStep F (γ (x (j + 1))) (γ (x (j + 1)) / 2) (x (j + 1)) =
          x (j + 2) := rfl
      have hmid : extragradientMid F (γ (x (j + 1))) (x (j + 1)) = xHat (j + 1) := rfl
      rw [hnext, hmid] at hj1
      linarith
  have hsum : (ζ * Δ₁ / 4) * ∑ k ∈ Finset.range (K + 1), ‖F (xHat k)‖ ^ 2 ≤
      ‖x₀ - xStar‖ ^ 2 := by
    rw [Finset.mul_sum]
    have h1 := htel K
    have hsq_nn : 0 ≤ ‖x (K + 1) - xStar‖ ^ 2 := sq_nonneg _
    linarith
  have hmin_sum : ((K + 1 : ℕ) : ℝ) * MonotoneEquation.minPrefixVal (fun k ↦ ‖F (xHat k)‖ ^ 2) K ≤
      ∑ k ∈ Finset.range (K + 1), ‖F (xHat k)‖ ^ 2 := by
    have h1 := Finset.sum_le_sum fun k (hk : k ∈ Finset.range (K + 1)) ↦
      MonotoneEquation.minPrefixVal_le_of_le (fun j ↦ ‖F (xHat j)‖ ^ 2)
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
    simpa [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using h1
  have hcomb : ((K + 1 : ℕ) : ℝ) * (ζ * Δ₁ / 4) *
      MonotoneEquation.minPrefixVal (fun k ↦ ‖F (xHat k)‖ ^ 2) K ≤ ‖x₀ - xStar‖ ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hmin_sum (by positivity : 0 ≤ ζ * Δ₁ / 4)
    linarith
  have hcoeff_pos : 0 < ((K + 1 : ℕ) : ℝ) * (ζ * Δ₁ / 4) := by positivity
  have hdiv : MonotoneEquation.minPrefixVal (fun k ↦ ‖F (xHat k)‖ ^ 2) K ≤
      ‖x₀ - xStar‖ ^ 2 / (((K + 1 : ℕ) : ℝ) * (ζ * Δ₁ / 4)) := by
    exact (le_div_iff₀' hcoeff_pos).mpr hcomb
  refine hdiv.trans_eq ?_
  dsimp only [ζ]
  field_simp [hL₀.ne', hA_pos.ne', hν.ne', hΔ_pos.ne']

/-- **Repaired Theorem 3.9 (`\label{theorem:weak_minty_alpha01}`, `repairedMono01Denom` form)**:
for `α ∈ (0, 1)`, if `F` is `ρ`-weak Minty around `F xStar = 0` and `α`-symmetric
`(L₀, L₁)`-Lipschitz, and `0 < repairedWeakMinty01Delta α L₀ L₁ ‖x₀ - xStar‖ ρ`, then extragradient
with `γ_k = stepMono01 F α L₀ L₁ x_k` and `ω_k = γ_k / 2` satisfies
`min_{0 ≤ k ≤ K} ‖F x̂_k‖² ≤ 4 * repairedMono01Denom α L₀ L₁ ‖x₀ - xStar‖ * ‖x₀ - xStar‖² /`
`(repairedWeakMinty01Delta α L₀ L₁ ‖x₀ - xStar‖ ρ * (K + 1))`. -/
theorem weakMinty_alpha01_rate_repaired {α L₀ L₁ ρ : ℝ} {F : E → E}
    (hF : IsAlphaSymL0L1 α L₀ L₁ F) (hα1 : α < 1)
    {xStar : E} (hxStar : F xStar = 0) (hwm : IsWeakMinty ρ xStar F) (x₀ : E) (K : ℕ)
    (hΔ : 0 < repairedWeakMinty01Delta α L₀ L₁ ‖x₀ - xStar‖ ρ) :
    let γ : E → ℝ := stepMono01 F α L₀ L₁
    let ω : E → ℝ := fun y ↦ γ y / 2
    let xHat : ℕ → E := extragradientMidIter F γ ω x₀
    let D : ℝ := repairedMono01Denom α L₀ L₁ ‖x₀ - xStar‖
    let Δ : ℝ := repairedWeakMinty01Delta α L₀ L₁ ‖x₀ - xStar‖ ρ
    MonotoneEquation.minPrefixVal (fun k ↦ ‖F (xHat k)‖ ^ 2) K ≤
      4 * D * ‖x₀ - xStar‖ ^ 2 / (Δ * ((K + 1 : ℕ) : ℝ)) := by
  intro γ ω xHat D Δ
  let x : ℕ → E := extragradientIter F γ ω x₀
  have hα0 : 0 < α := hF.alpha_pos
  have h1a : 0 < 1 - α := sub_pos.mpr hα1
  have hL₀_nn : 0 ≤ L₀ := hF.L₀_nonneg
  have hL₁_nn : 0 ≤ L₁ := hF.L₁_nonneg
  have hρ_nn : 0 ≤ ρ := hwm.1
  have hK0_nn : 0 ≤ propK0 α L₀ := propK0_nonneg hL₀_nn
  have hK1_nn : 0 ≤ propK1 α L₁ := propK1_nonneg hL₁_nn
  have hK2_nn : 0 ≤ propK2 α L₁ := propK2_nonneg hα1.le hL₁_nn
  have hM_nn : 0 ≤ alphaNormBound α L₀ L₁ ‖x₀ - xStar‖ :=
    alphaNormBound_nonneg hα1.le hL₀_nn hL₁_nn (norm_nonneg _)
  have hD_pos : 0 < D := by
    have hD_nn : 0 ≤ D := repairedMono01Denom_nonneg hα1.le hL₀_nn hL₁_nn (norm_nonneg _)
    rcases eq_or_lt_of_le hD_nn with h0 | hpos
    · exfalso
      have hΔ_eq : Δ = 1 / D - 4 * ρ := repairedWeakMinty01Delta_def α L₀ L₁ ‖x₀ - xStar‖ ρ
      rw [← h0, div_zero] at hΔ_eq
      linarith
    · exact hpos
  have hnot_both : 0 < L₀ ∨ 0 < L₁ := by
    by_contra hboth
    push Not at hboth
    have hL₀0 : L₀ = 0 := le_antisymm hboth.1 hL₀_nn
    have hL₁0 : L₁ = 0 := le_antisymm hboth.2 hL₁_nn
    have hD0 : D = 0 := by
      dsimp only [D]
      rw [repairedMono01Denom_def, hL₀0, hL₁0, propK0_def, propK1_zero, propK2_zero hα1,
        Real.zero_rpow h1a.ne']
      simp
    linarith
  have hstep_nonzero : ∀ y : E, F y ≠ 0 → ‖y - xStar‖ ≤ ‖x₀ - xStar‖ →
      (1 / D) ≤ γ y ∧
        ‖extragradientStep F (γ y) (γ y / 2) y - xStar‖ ^ 2 ≤
          ‖y - xStar‖ ^ 2 - (Δ / (4 * D)) * ‖F (extragradientMid F (γ y) y)‖ ^ 2 := by
    intro y hFy_ne hy
    have hFy_pos : 0 < ‖F y‖ := norm_pos_iff.mpr hFy_ne
    have hFy_bound : ‖F y‖ ^ α ≤ alphaNormBound α L₀ L₁ ‖x₀ - xStar‖ := by
      have hlip := hF.norm_sub_le_alpha hα1 xStar y
      rw [hxStar, zero_sub, norm_neg, norm_zero, Real.zero_rpow hα0.ne', mul_zero, add_zero,
        norm_sub_rev xStar] at hlip
      have hF_le : ‖F y‖ ≤
          (propK0 α L₀ + propK2 α L₁ * ‖x₀ - xStar‖ ^ (α / (1 - α))) * ‖x₀ - xStar‖ := by
        have h1' : propK0 α L₀ + propK2 α L₁ * ‖y - xStar‖ ^ (α / (1 - α)) ≤
            propK0 α L₀ + propK2 α L₁ * ‖x₀ - xStar‖ ^ (α / (1 - α)) := by gcongr
        calc ‖F y‖ ≤ (propK0 α L₀ + propK2 α L₁ * ‖y - xStar‖ ^ (α / (1 - α))) * ‖y - xStar‖ :=
              hlip
          _ ≤ (propK0 α L₀ + propK2 α L₁ * ‖x₀ - xStar‖ ^ (α / (1 - α))) * ‖x₀ - xStar‖ := by
              gcongr
      have hrpow := Real.rpow_le_rpow (norm_nonneg _) hF_le hα0.le
      rwa [Real.mul_rpow (by positivity) (norm_nonneg _), ← alphaNormBound_def] at hrpow
    set den_y : ℝ := 2 * Real.sqrt 2 * propK0 α L₀ +
      (2 * Real.sqrt 2 * propK1 α L₁ + 2 ^ (3 * (1 - α) / 2) * propK2 α L₁ ^ (1 - α)) *
        ‖F y‖ ^ α
    have hden_pos : 0 < den_y := by
      rcases hnot_both with hL₀_pos | hL₁_pos
      · have hK0_pos : 0 < propK0 α L₀ := by rw [propK0_def]; positivity
        positivity
      · have hK1_pos : 0 < propK1 α L₁ := by rw [propK1_def]; positivity
        have hFy_rpow : 0 < ‖F y‖ ^ α := Real.rpow_pos_of_pos hFy_pos α
        have h1 : 0 ≤ 2 * Real.sqrt 2 * propK0 α L₀ := by positivity
        have h2 : 0 ≤ 2 ^ (3 * (1 - α) / 2) * propK2 α L₁ ^ (1 - α) * ‖F y‖ ^ α := by positivity
        dsimp only [den_y]
        nlinarith [mul_pos (by positivity : 0 < 2 * Real.sqrt 2 * propK1 α L₁) hFy_rpow]
    have hγ_eq : γ y = 1 / den_y := stepMono01_apply F α L₀ L₁ y
    have hγ_pos : 0 < γ y := by rw [hγ_eq]; exact div_pos zero_lt_one hden_pos
    have hden_le : den_y ≤ D := by
      dsimp only [den_y, D]
      rw [repairedMono01Denom_def]
      gcongr
    have hγ_ge : 1 / D ≤ γ y := by
      rw [hγ_eq]
      exact div_le_div_of_nonneg_left zero_le_one hden_pos hden_le
    have hΔ_eq : Δ = 1 / D - 4 * ρ := repairedWeakMinty01Delta_def α L₀ L₁ ‖x₀ - xStar‖ ρ
    have h1 := extragradient_weakMinty_oneStep hwm y (γ y) hγ_pos.le
    have h2 := stepMono01_sq_norm_sub_le hF hα1 y
    have hquad_nn :
        0 ≤ (γ y ^ 2 / 2) * (‖F y‖ ^ 2 - ‖F y - F (extragradientMid F (γ y) y)‖ ^ 2) := by
      linarith [show (1 / 8 : ℝ) * γ y ^ 2 * ‖F y‖ ^ 2 ≤ γ y ^ 2 * ‖F y‖ ^ 2 by
        have : 0 ≤ γ y ^ 2 * ‖F y‖ ^ 2 := by positivity
        linarith]
    have hcoeff_ge : Δ / (4 * D) ≤ (γ y / 4) * (γ y - 4 * ρ) := by
      have hsub_ge : Δ ≤ γ y - 4 * ρ := by linarith [hΔ_eq]
      calc Δ / (4 * D) = ((1 / D) / 4) * Δ := by ring
        _ ≤ (γ y / 4) * (γ y - 4 * ρ) := by
            refine mul_le_mul (div_le_div_of_nonneg_right hγ_ge (by norm_num)) hsub_ge hΔ.le ?_
            positivity
    have hterm_ge : (Δ / (4 * D)) * ‖F (extragradientMid F (γ y) y)‖ ^ 2 ≤
        (γ y / 4) * (γ y - 4 * ρ) * ‖F (extragradientMid F (γ y) y)‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hcoeff_ge (sq_nonneg _)
    exact ⟨hγ_ge, by linarith⟩
  have hstep_all : ∀ y : E, ‖y - xStar‖ ≤ ‖x₀ - xStar‖ →
      ‖extragradientStep F (γ y) (γ y / 2) y - xStar‖ ^ 2 ≤
        ‖y - xStar‖ ^ 2 - (Δ / (4 * D)) * ‖F (extragradientMid F (γ y) y)‖ ^ 2 := by
    intro y hy
    by_cases hFy0 : F y = 0
    · have hmid : extragradientMid F (γ y) y = y := by simp [extragradientMid_apply, hFy0]
      have hstep0 : extragradientStep F (γ y) (γ y / 2) y = y := by
        simp [extragradientStep_apply, hFy0]
      rw [hmid, hstep0, hFy0, norm_zero, zero_pow two_ne_zero, mul_zero, sub_zero]
    · exact (hstep_nonzero y hFy0 hy).2
  have hmono_dist : ∀ m : ℕ, ‖x m - xStar‖ ≤ ‖x₀ - xStar‖ := by
    intro m
    induction m with
    | zero => exact le_rfl
    | succ j ih =>
      have hj := hstep_all (x j) ih
      have hnn : 0 ≤ (Δ / (4 * D)) * ‖F (extragradientMid F (γ (x j)) (x j))‖ ^ 2 := by
        positivity
      have hsq : ‖x (j + 1) - xStar‖ ^ 2 ≤ ‖x j - xStar‖ ^ 2 := by
        change ‖extragradientStep F (γ (x j)) (γ (x j) / 2) (x j) - xStar‖ ^ 2 ≤
          ‖x j - xStar‖ ^ 2
        linarith
      exact ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq).trans ih
  have htel : ∀ m : ℕ,
      ∑ k ∈ Finset.range (m + 1), (Δ / (4 * D)) * ‖F (xHat k)‖ ^ 2 + ‖x (m + 1) - xStar‖ ^ 2 ≤
        ‖x₀ - xStar‖ ^ 2 := by
    intro m
    induction m with
    | zero =>
      have h0 := hstep_all (x 0) (hmono_dist 0)
      rw [zero_add, Finset.sum_range_one]
      have hx0 : x 0 = x₀ := rfl
      have hx1 : extragradientStep F (γ (x 0)) (γ (x 0) / 2) (x 0) = x 1 := rfl
      have hxh0 : extragradientMid F (γ (x 0)) (x 0) = xHat 0 := rfl
      rw [hx1, hxh0] at h0
      rw [hx0] at h0
      linarith [h0]
    | succ j ih =>
      rw [Finset.sum_range_succ]
      have hj1 := hstep_all (x (j + 1)) (hmono_dist (j + 1))
      have hnext : extragradientStep F (γ (x (j + 1))) (γ (x (j + 1)) / 2) (x (j + 1)) =
          x (j + 2) := rfl
      have hmid : extragradientMid F (γ (x (j + 1))) (x (j + 1)) = xHat (j + 1) := rfl
      rw [hnext, hmid] at hj1
      linarith
  have hsum : (Δ / (4 * D)) * ∑ k ∈ Finset.range (K + 1), ‖F (xHat k)‖ ^ 2 ≤ ‖x₀ - xStar‖ ^ 2 := by
    rw [Finset.mul_sum]
    have h1 := htel K
    have hsq_nn : 0 ≤ ‖x (K + 1) - xStar‖ ^ 2 := sq_nonneg _
    linarith
  have hmin_sum : ((K + 1 : ℕ) : ℝ) * MonotoneEquation.minPrefixVal (fun k ↦ ‖F (xHat k)‖ ^ 2) K ≤
      ∑ k ∈ Finset.range (K + 1), ‖F (xHat k)‖ ^ 2 := by
    have h1 := Finset.sum_le_sum fun k (hk : k ∈ Finset.range (K + 1)) ↦
      MonotoneEquation.minPrefixVal_le_of_le (fun j ↦ ‖F (xHat j)‖ ^ 2)
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
    simpa [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using h1
  have hcomb : ((K + 1 : ℕ) : ℝ) * (Δ / (4 * D)) *
      MonotoneEquation.minPrefixVal (fun k ↦ ‖F (xHat k)‖ ^ 2) K ≤ ‖x₀ - xStar‖ ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hmin_sum (by positivity : 0 ≤ Δ / (4 * D))
    linarith
  have hcoeff_pos : 0 < ((K + 1 : ℕ) : ℝ) * (Δ / (4 * D)) := by positivity
  have hdiv : MonotoneEquation.minPrefixVal (fun k ↦ ‖F (xHat k)‖ ^ 2) K ≤
      ‖x₀ - xStar‖ ^ 2 / (((K + 1 : ℕ) : ℝ) * (Δ / (4 * D))) := by
    exact (le_div_iff₀' hcoeff_pos).mpr hcomb
  refine hdiv.trans_eq ?_
  field_simp [hD_pos.ne', hΔ.ne']

/-- **Repaired Theorem 3.9 (`\label{theorem:weak_minty_alpha01}`, expanded form)**: under the same
hypotheses as `weakMinty_alpha01_rate_repaired`,
`min_{0 ≤ k ≤ K} ‖F x̂_k‖² ≤ 8 √2 (K₀ + (K₁ + 2 ^ (-3α / 2) * K₂ ^ (1 - α)) * M_α) ‖x₀ - xStar‖² /`
`(repairedWeakMinty01Delta α L₀ L₁ ‖x₀ - xStar‖ ρ * (K + 1))`. -/
theorem weakMinty_alpha01_rate {α L₀ L₁ ρ : ℝ} {F : E → E}
    (hF : IsAlphaSymL0L1 α L₀ L₁ F) (hα1 : α < 1)
    {xStar : E} (hxStar : F xStar = 0) (hwm : IsWeakMinty ρ xStar F) (x₀ : E) (K : ℕ)
    (hΔ : 0 < repairedWeakMinty01Delta α L₀ L₁ ‖x₀ - xStar‖ ρ) :
    let γ : E → ℝ := stepMono01 F α L₀ L₁
    let ω : E → ℝ := fun y ↦ γ y / 2
    let xHat : ℕ → E := extragradientMidIter F γ ω x₀
    let Δ : ℝ := repairedWeakMinty01Delta α L₀ L₁ ‖x₀ - xStar‖ ρ
    MonotoneEquation.minPrefixVal (fun k ↦ ‖F (xHat k)‖ ^ 2) K ≤
      8 * Real.sqrt 2 * (propK0 α L₀ +
        (propK1 α L₁ + (2 : ℝ) ^ (-3 * α / 2) * propK2 α L₁ ^ (1 - α)) *
          alphaNormBound α L₀ L₁ ‖x₀ - xStar‖) * ‖x₀ - xStar‖ ^ 2 /
        (Δ * ((K + 1 : ℕ) : ℝ)) := by
  have h1 := weakMinty_alpha01_rate_repaired hF hα1 hxStar hwm x₀ K hΔ
  refine h1.trans_eq ?_
  rw [repairedMono01Denom_eq_expanded α L₀ L₁ ‖x₀ - xStar‖]
  ring

end WeakMintyRates

end Papers.arxiv_2510_22421
