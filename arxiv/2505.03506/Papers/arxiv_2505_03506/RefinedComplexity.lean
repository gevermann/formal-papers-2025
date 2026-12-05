module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaojun Chen, C. T. Kelley, Lei Wang, "A
   New Complexity Result for Strongly Convex Optimization with Locally $\alpha$-H{\"o}lder
   Continuous Gradients", arXiv:2505.03506, https://arxiv.org/abs/2505.03506. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/


public import Papers.arxiv_2505_03506.GradientFlow

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Refined Fixed-Stepsize Gradient Descent Complexity Near the Minimizer

Formalization of Section 5 (`\label{thm:refined}`, `Complexity.tex`, lines 663–738) from
Chen–Kelley–Wang (`arXiv:2505.03506`) under standard Lean axioms:

- Single-step squared-distance contraction inequality (`gradientDescent_refined_one_step`,
  `\eqref{eq:u-k+1}`).
- One-step exact convergence in the boundary case `α = 1 ∧ μ = β`
  (`gradientDescent_refined_eq_case`).
- Full refined iteration complexity `O(log(1 / ε) * ε ^ (2 * α - 2))` when `‖u₀ - u*‖ ≤ δ`
  (`gradientDescent_refined_complexity`, Theorem 3).

## Main declarations

- `gradientDescent_refined_one_step`.
- `gradientDescent_refined_eq_case`.
- `gradientDescent_refined_complexity` (Theorem 3).

## Source correspondence

- `Complexity.tex`, Section 5 (`\label{thm:refined}`,
  lines 663–738): `gradientDescent_refined_one_step`, `gradientDescent_refined_eq_case`,
  `gradientDescent_refined_complexity`.

## Formalization Notes

None.
-/

public section

open Filter Metric Set Topology
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2505_03506

/-! ### 5. Refined Complexity Near the Minimizer (Theorem 3) -/

section RefinedComplexity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

/-- Single-step contraction inequality from Theorem 3 (`\eqref{eq:u-k+1}`): for `‖x - u*‖ ≤ δ`
and `0 < ε ≤ ‖x - u*‖`, one step of gradient descent with `τ = μ * β ^ (-2) * ε ^ (2 - 2 * α)`
contracts `‖x - u*‖ ^ 2` by `1 - μ ^ 2 * β ^ (-2) * ε ^ (2 - 2 * α)`. -/
theorem gradientDescent_refined_one_step {f : H → ℝ} {μ α β δ : ℝ}
    (h : StrongConvexGradientAssumptions f μ α β δ) {x : H}
    (hx : ‖x - strongConvexMinimizer h.mu_pos h.strongConvexOn‖ ≤ δ)
    {ε : ℝ} (hε : 0 < ε)
    (hε_le : ε ≤ ‖x - strongConvexMinimizer h.mu_pos h.strongConvexOn‖) :
    let u_star := strongConvexMinimizer h.mu_pos h.strongConvexOn
    let τ := μ * β ^ (-2 : ℝ) * ε ^ (2 - 2 * α)
    ‖(x - τ • gradient f x) - u_star‖ ^ 2 ≤
      (1 - μ ^ 2 * β ^ (-2 : ℝ) * ε ^ (2 - 2 * α)) * ‖x - u_star‖ ^ 2 := by
  dsimp only
  let u_star := strongConvexMinimizer h.mu_pos h.strongConvexOn
  let τ := μ * β ^ (-2 : ℝ) * ε ^ (2 - 2 * α)
  have hτ_nonneg : 0 ≤ τ := mul_nonneg (mul_nonneg h.mu_pos.le
    (Real.rpow_nonneg h.beta_pos.le _)) (Real.rpow_nonneg hε.le _)
  have hgrad0 : gradient f u_star = 0 :=
    gradient_strongConvexMinimizer_eq_zero h.mu_pos h.strongConvexOn h.contDiff
  have hsc : μ * ‖x - u_star‖ ^ 2 ≤ ⟪gradient f x, x - u_star⟫_ℝ := by
    have h1 := h.inner_sub_ge u_star x
    rwa [hgrad0, sub_zero] at h1
  have hholder : ‖gradient f x‖ ≤ β * ‖x - u_star‖ ^ α := by
    have h1 := h.locallyHolderUniform.apply_le hx
    rwa [hgrad0, sub_zero] at h1
  have hβx : 0 ≤ β * ‖x - u_star‖ ^ α :=
    mul_nonneg h.beta_pos.le (Real.rpow_nonneg (norm_nonneg _) _)
  have hgrad_sq : ‖gradient f x‖ ^ 2 ≤ β ^ 2 * ε ^ (2 * α - 2) * ‖x - u_star‖ ^ 2 := by
    have hx_pos : 0 < ‖x - u_star‖ := lt_of_lt_of_le hε hε_le
    have hsq1 : ‖gradient f x‖ ^ 2 ≤ β ^ 2 * ‖x - u_star‖ ^ (2 * α) := by
      calc ‖gradient f x‖ ^ 2
          ≤ (β * ‖x - u_star‖ ^ α) ^ 2 :=
            sq_le_sq.mpr (by
              rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hβx]
              exact hholder)
        _ = β ^ 2 * (‖x - u_star‖ ^ α) ^ (2 : ℝ) := by
            rw [mul_pow, Real.rpow_two]
        _ = β ^ 2 * ‖x - u_star‖ ^ (2 * α) := by
            rw [← Real.rpow_mul (norm_nonneg _), mul_comm α 2]
    have hexp_split : ‖x - u_star‖ ^ (2 * α) = ‖x - u_star‖ ^ (2 * α - 2) * ‖x - u_star‖ ^ 2 := by
      rw [← Real.rpow_two ‖x - u_star‖, ← Real.rpow_add hx_pos (2 * α - 2) 2]
      norm_num
    have hpow_le : ‖x - u_star‖ ^ (2 * α - 2) ≤ ε ^ (2 * α - 2) :=
      Real.rpow_le_rpow_of_nonpos hε hε_le (by linarith [h.alpha_le_one])
    calc ‖gradient f x‖ ^ 2 ≤ β ^ 2 * (‖x - u_star‖ ^ (2 * α - 2) * ‖x - u_star‖ ^ 2) := by
          rwa [hexp_split] at hsq1
      _ ≤ β ^ 2 * (ε ^ (2 * α - 2) * ‖x - u_star‖ ^ 2) := by gcongr
      _ = β ^ 2 * ε ^ (2 * α - 2) * ‖x - u_star‖ ^ 2 := by ring
  have hvec : (x - τ • gradient f x) - u_star = (x - u_star) - τ • gradient f x := by abel
  have hexpand : ‖(x - τ • gradient f x) - u_star‖ ^ 2 ≤
      (1 - 2 * μ * τ + β ^ 2 * τ ^ 2 * ε ^ (2 * α - 2)) * ‖x - u_star‖ ^ 2 := by
    rw [hvec, norm_sub_sq_real, inner_smul_right, real_inner_comm, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg hτ_nonneg, mul_pow]
    have h1 : 2 * (τ * ⟪gradient f x, x - u_star⟫_ℝ) ≥ 2 * (τ * (μ * ‖x - u_star‖ ^ 2)) := by
      gcongr
    have h2 : τ ^ 2 * ‖gradient f x‖ ^ 2 ≤
        τ ^ 2 * (β ^ 2 * ε ^ (2 * α - 2) * ‖x - u_star‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hgrad_sq (sq_nonneg τ)
    linarith
  have hcoeff : 1 - 2 * μ * τ + β ^ 2 * τ ^ 2 * ε ^ (2 * α - 2) =
      1 - μ ^ 2 * β ^ (-2 : ℝ) * ε ^ (2 - 2 * α) := by
    dsimp [τ]
    have hβ_pow : β ^ 2 * (β ^ (-2 : ℝ)) ^ 2 = β ^ (-2 : ℝ) := by
      rw [← Real.rpow_two β, ← Real.rpow_two (β ^ (-2 : ℝ)),
        ← Real.rpow_mul h.beta_pos.le, ← Real.rpow_add h.beta_pos]
      norm_num
    have hε_pow : (ε ^ (2 - 2 * α)) ^ 2 * ε ^ (2 * α - 2) = ε ^ (2 - 2 * α) := by
      rw [← Real.rpow_two (ε ^ (2 - 2 * α)), ← Real.rpow_mul hε.le,
        ← Real.rpow_add hε]
      congr 1
      ring
    calc 1 - 2 * μ * (μ * β ^ (-2 : ℝ) * ε ^ (2 - 2 * α)) +
          β ^ 2 * (μ * β ^ (-2 : ℝ) * ε ^ (2 - 2 * α)) ^ 2 * ε ^ (2 * α - 2)
        = 1 - 2 * (μ ^ 2 * β ^ (-2 : ℝ) * ε ^ (2 - 2 * α)) +
            μ ^ 2 * (β ^ 2 * (β ^ (-2 : ℝ)) ^ 2) *
              ((ε ^ (2 - 2 * α)) ^ 2 * ε ^ (2 * α - 2)) := by ring
      _ = 1 - μ ^ 2 * β ^ (-2 : ℝ) * ε ^ (2 - 2 * α) := by
            rw [hβ_pow, hε_pow]
            ring
  rwa [hcoeff] at hexpand

/-- Boundary case `α = 1 ∧ μ = β` of Theorem 3: when `‖u₀ - u*‖ ≤ δ`, gradient descent with
stepsize `τ = μ * β ^ (-2) * ε ^ (2 - 2 * α) = 1 / μ` reaches `u*` in a single step for every
`ε > 0`. -/
theorem gradientDescent_refined_eq_case {f : H → ℝ} {μ α β δ : ℝ}
    (h : StrongConvexGradientAssumptions f μ α β δ) (heq : α = 1 ∧ μ = β) {u₀ : H}
    (hu₀ : ‖u₀ - strongConvexMinimizer h.mu_pos h.strongConvexOn‖ ≤ δ)
    {ε : ℝ} (hε : 0 < ε) :
    let u_star := strongConvexMinimizer h.mu_pos h.strongConvexOn
    let τ := μ * β ^ (-2 : ℝ) * ε ^ (2 - 2 * α)
    ‖gradientDescentIterate f τ u₀ 1 - u_star‖ ≤ ε := by
  dsimp only
  rcases heq with ⟨rfl, rfl⟩
  let u_star := strongConvexMinimizer h.mu_pos h.strongConvexOn
  let τ := μ * μ ^ (-2 : ℝ) * ε ^ (2 - 2 * (1 : ℝ))
  have hμ_inv_nonneg : 0 ≤ μ⁻¹ := inv_nonneg.mpr h.mu_pos.le
  rcases lt_or_ge ‖u₀ - u_star‖ ε with hlt | hge
  · have hgrad0 : gradient f u_star = 0 :=
      gradient_strongConvexMinimizer_eq_zero h.mu_pos h.strongConvexOn h.contDiff
    have hsc : μ * ‖u₀ - u_star‖ ^ 2 ≤ ⟪gradient f u₀, u₀ - u_star⟫_ℝ := by
      have h1 := h.inner_sub_ge u_star u₀
      rwa [hgrad0, sub_zero] at h1
    have hholder : ‖gradient f u₀‖ ≤ μ * ‖u₀ - u_star‖ := by
      have h1 := h.locallyHolderUniform.apply_le hu₀
      rwa [hgrad0, sub_zero, Real.rpow_one] at h1
    have hμu : 0 ≤ μ * ‖u₀ - u_star‖ := mul_nonneg h.mu_pos.le (norm_nonneg _)
    have hτ_eq : τ = μ⁻¹ := by
      dsimp [τ]
      have h20 : (2 : ℝ) - 2 * 1 = 0 := by norm_num
      rw [h20, Real.rpow_zero, mul_one, Real.rpow_neg h.mu_pos.le, Real.rpow_two]
      field_simp [h.mu_pos.ne']
    have hsq : ‖gradientDescentIterate f τ u₀ 1 - u_star‖ ^ 2 ≤ 0 := by
      rw [gradientDescentIterate_succ, gradientDescentIterate_zero]
      have hvec : (u₀ - τ • gradient f u₀) - u_star = (u₀ - u_star) - τ • gradient f u₀ := by abel
      rw [hvec, norm_sub_sq_real, inner_smul_right, real_inner_comm, norm_smul,
        Real.norm_eq_abs, hτ_eq, abs_of_nonneg hμ_inv_nonneg, mul_pow]
      have hgrad_sq : ‖gradient f u₀‖ ^ 2 ≤ μ ^ 2 * ‖u₀ - u_star‖ ^ 2 := by
        calc ‖gradient f u₀‖ ^ 2 ≤ (μ * ‖u₀ - u_star‖) ^ 2 :=
              sq_le_sq.mpr (by
                rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hμu]
                exact hholder)
          _ = μ ^ 2 * ‖u₀ - u_star‖ ^ 2 := mul_pow _ _ 2
      have h1 : 2 * (μ⁻¹ * ⟪gradient f u₀, u₀ - u_star⟫_ℝ) ≥
          2 * (μ⁻¹ * (μ * ‖u₀ - u_star‖ ^ 2)) := by gcongr
      have h2 : (μ⁻¹) ^ 2 * ‖gradient f u₀‖ ^ 2 ≤ (μ⁻¹) ^ 2 * (μ ^ 2 * ‖u₀ - u_star‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hgrad_sq (sq_nonneg _)
      have hid1 : μ⁻¹ * (μ * ‖u₀ - u_star‖ ^ 2) = ‖u₀ - u_star‖ ^ 2 := by
        field_simp [h.mu_pos.ne']
      have hid2 : (μ⁻¹) ^ 2 * (μ ^ 2 * ‖u₀ - u_star‖ ^ 2) = ‖u₀ - u_star‖ ^ 2 := by
        field_simp [h.mu_pos.ne']
      linarith
    have hzero : ‖gradientDescentIterate f τ u₀ 1 - u_star‖ = 0 := by
      nlinarith [sq_nonneg ‖gradientDescentIterate f τ u₀ 1 - u_star‖,
        norm_nonneg (gradientDescentIterate f τ u₀ 1 - u_star)]
    rw [hzero]
    exact hε.le
  · have hstep := gradientDescent_refined_one_step h hu₀ hε hge
    dsimp only at hstep
    have hr1 : μ ^ 2 * μ ^ (-2 : ℝ) * ε ^ (2 - 2 * (1 : ℝ)) = 1 := by
      have h20 : (2 : ℝ) - 2 * 1 = 0 := by norm_num
      rw [h20, Real.rpow_zero, mul_one, Real.rpow_neg h.mu_pos.le, Real.rpow_two]
      field_simp [h.mu_pos.ne']
    rw [gradientDescentIterate_succ, gradientDescentIterate_zero]
    rw [hr1, sub_self, zero_mul] at hstep
    have hzero : ‖(u₀ - τ • gradient f u₀) - u_star‖ = 0 := by
      nlinarith [sq_nonneg ‖(u₀ - τ • gradient f u₀) - u_star‖,
        norm_nonneg ((u₀ - τ • gradient f u₀) - u_star)]
    rw [hzero]
    exact hε.le

/-- **Theorem 3**: Refined fixed-stepsize gradient descent iteration
complexity when `‖u₀ - u*‖ ≤ δ`. For sufficiently small `ε > 0`, with stepsize
`τ = μ * β ^ (-2) * ε ^ (2 - 2 * α)`, an `ε`-accurate iterate is reached within
`⌈(2 * β ^ 2 / μ ^ 2) * log (‖u₀ - u*‖ / ε) * ε ^ (2 * α - 2)⌉₊` steps. -/
theorem gradientDescent_refined_complexity {f : H → ℝ} {μ α β δ : ℝ}
    (h : StrongConvexGradientAssumptions f μ α β δ) {u₀ : H}
    (hu₀ : ‖u₀ - strongConvexMinimizer h.mu_pos h.strongConvexOn‖ ≤ δ) :
    ∃ ε₀ > 0, ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀,
      let u_star := strongConvexMinimizer h.mu_pos h.strongConvexOn
      let τ := μ * β ^ (-2 : ℝ) * ε ^ (2 - 2 * α)
      let N := ⌈(2 * β ^ 2 / μ ^ 2) * Real.log (‖u₀ - u_star‖ / ε) * ε ^ (2 * α - 2)⌉₊
      ∃ k ≤ N, ‖gradientDescentIterate f τ u₀ k - u_star‖ ≤ ε := by
  let u_star := strongConvexMinimizer h.mu_pos h.strongConvexOn
  rcases eq_or_ne u₀ u_star with rfl | hne
  · refine ⟨1, zero_lt_one, fun ε hε ↦ ?_⟩
    dsimp only
    refine ⟨0, Nat.zero_le _, ?_⟩
    rw [gradientDescentIterate_zero, sub_self, norm_zero]
    exact hε.1.le
  · have hR_pos0 : 0 < ‖u₀ - u_star‖ := norm_sub_pos_iff.mpr hne
    by_cases hreg : α < 1 ∨ μ < β
    · have hex_ε₀ : ∃ ε₀ > 0, ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀,
          μ ^ 2 * β ^ (-2 : ℝ) * ε ^ (2 - 2 * α) < 1 := by
        rcases hreg with hα_lt | hμ_lt
        · have hp : 0 < 2 - 2 * α := by linarith
          let ε₀ : ℝ := ((β / μ) ^ 2) ^ (1 / (2 - 2 * α))
          refine ⟨ε₀, Real.rpow_pos_of_pos (sq_pos_of_pos (div_pos h.beta_pos h.mu_pos)) _,
            fun ε hε ↦ ?_⟩
          have hpow := Real.rpow_lt_rpow hε.1.le hε.2 hp
          dsimp [ε₀] at hpow
          rw [← Real.rpow_mul (sq_nonneg _), one_div_mul_cancel hp.ne', Real.rpow_one] at hpow
          rw [Real.rpow_neg h.beta_pos.le, Real.rpow_two, ← div_eq_mul_inv,
            div_mul_eq_mul_div, div_lt_one (sq_pos_of_pos h.beta_pos)]
          rw [div_pow, lt_div_iff₀ (sq_pos_of_pos h.mu_pos)] at hpow
          linarith
        · refine ⟨1, zero_lt_one, fun ε hε ↦ ?_⟩
          have hε_le1 : ε ^ (2 - 2 * α) ≤ 1 :=
            Real.rpow_le_one hε.1.le hε.2.le (by linarith [h.alpha_le_one])
          rw [Real.rpow_neg h.beta_pos.le, Real.rpow_two]
          have h1 : μ ^ 2 * (β ^ 2)⁻¹ < 1 := by
            rw [← div_eq_mul_inv, div_lt_one (sq_pos_of_pos h.beta_pos)]
            exact sq_lt_sq.mpr (by
              rw [abs_of_nonneg h.mu_pos.le, abs_of_nonneg h.beta_pos.le]
              exact hμ_lt)
          calc μ ^ 2 * (β ^ 2)⁻¹ * ε ^ (2 - 2 * α)
              ≤ μ ^ 2 * (β ^ 2)⁻¹ * 1 := mul_le_mul_of_nonneg_left hε_le1 (by positivity)
            _ < 1 := by linarith
      obtain ⟨ε₀, hε₀, hr_lt1⟩ := hex_ε₀
      refine ⟨ε₀, hε₀, fun ε hε ↦ ?_⟩
      dsimp only
      let τ := μ * β ^ (-2 : ℝ) * ε ^ (2 - 2 * α)
      let r := μ ^ 2 * β ^ (-2 : ℝ) * ε ^ (2 - 2 * α)
      let N := ⌈(2 * β ^ 2 / μ ^ 2) * Real.log (‖u₀ - u_star‖ / ε) * ε ^ (2 * α - 2)⌉₊
      have hr_pos : 0 < r := mul_pos (mul_pos (sq_pos_of_pos h.mu_pos)
        (Real.rpow_pos_of_pos h.beta_pos (-2 : ℝ))) (Real.rpow_pos_of_pos hε.1 _)
      have hr1 : r < 1 := hr_lt1 ε hε
      have h1r_nonneg : 0 ≤ 1 - r := sub_nonneg.mpr hr1.le
      have h1r_le1 : 1 - r ≤ 1 := by linarith
      by_contra! hgt
      have hind : ∀ k ≤ N,
          ‖gradientDescentIterate f τ u₀ k - u_star‖ ≤ δ ∧
            ‖gradientDescentIterate f τ u₀ k - u_star‖ ^ 2 ≤ (1 - r) ^ k * ‖u₀ - u_star‖ ^ 2 := by
        intro k
        induction k with
        | zero =>
            intro _
            rw [gradientDescentIterate_zero, pow_zero, one_mul]
            exact ⟨hu₀, le_rfl⟩
        | succ j ih =>
            intro hj1
            have hj : j ≤ N := Nat.le_of_succ_le hj1
            obtain ⟨hj_δ, hj_sq⟩ := ih hj
            have hstep := gradientDescent_refined_one_step h hj_δ hε.1 (hgt j hj).le
            dsimp only at hstep
            have hj1_sq :
                ‖gradientDescentIterate f τ u₀ (j + 1) - u_star‖ ^ 2 ≤
                  (1 - r) ^ (j + 1) * ‖u₀ - u_star‖ ^ 2 := by
              rw [gradientDescentIterate_succ]
              calc ‖(gradientDescentIterate f τ u₀ j -
                      τ • gradient f (gradientDescentIterate f τ u₀ j)) - u_star‖ ^ 2
                  ≤ (1 - r) * ‖gradientDescentIterate f τ u₀ j - u_star‖ ^ 2 := hstep
                _ ≤ (1 - r) * ((1 - r) ^ j * ‖u₀ - u_star‖ ^ 2) :=
                    mul_le_mul_of_nonneg_left hj_sq h1r_nonneg
                _ = (1 - r) ^ (j + 1) * ‖u₀ - u_star‖ ^ 2 := by rw [pow_succ']; ring
            refine ⟨?_, hj1_sq⟩
            have hpow_le1 : (1 - r) ^ (j + 1) ≤ 1 := pow_le_one₀ h1r_nonneg h1r_le1
            have hle_δ_sq : ‖gradientDescentIterate f τ u₀ (j + 1) - u_star‖ ^ 2 ≤ δ ^ 2 := by
              calc ‖gradientDescentIterate f τ u₀ (j + 1) - u_star‖ ^ 2
                  ≤ (1 - r) ^ (j + 1) * ‖u₀ - u_star‖ ^ 2 := hj1_sq
                _ ≤ 1 * δ ^ 2 := by gcongr
                _ = δ ^ 2 := one_mul _
            exact le_of_sq_le_sq hle_δ_sq h.delta_pos.le
      have h0_gt : ε < ‖u₀ - u_star‖ := by
        simpa only [gradientDescentIterate_zero] using hgt 0 (Nat.zero_le N)
      have hR_pos : 0 < ‖u₀ - u_star‖ := hε.1.trans h0_gt
      have hNr : 2 * Real.log (‖u₀ - u_star‖ / ε) ≤ (N : ℝ) * r := by
        have hceil :
            (2 * β ^ 2 / μ ^ 2) * Real.log (‖u₀ - u_star‖ / ε) * ε ^ (2 * α - 2) ≤ (N : ℝ) :=
          Nat.le_ceil _
        have hmul := mul_le_mul_of_nonneg_right hceil hr_pos.le
        have hβ_inv : β ^ 2 * β ^ (-2 : ℝ) = 1 := by
          rw [Real.rpow_neg h.beta_pos.le, Real.rpow_two]; field_simp [h.beta_pos.ne']
        have hε_inv : ε ^ (2 * α - 2) * ε ^ (2 - 2 * α) = 1 := by
          rw [← Real.rpow_add hε.1]
          have h0 : 2 * α - 2 + (2 - 2 * α) = 0 := by ring
          rw [h0, Real.rpow_zero]
        have hid :
            (2 * β ^ 2 / μ ^ 2) * Real.log (‖u₀ - u_star‖ / ε) * ε ^ (2 * α - 2) * r =
              2 * Real.log (‖u₀ - u_star‖ / ε) := by
          dsimp [r]
          calc (2 * β ^ 2 / μ ^ 2) * Real.log (‖u₀ - u_star‖ / ε) * ε ^ (2 * α - 2) *
                  (μ ^ 2 * β ^ (-2 : ℝ) * ε ^ (2 - 2 * α))
              = 2 * (β ^ 2 * β ^ (-2 : ℝ)) * (μ ^ 2 / μ ^ 2) *
                  (ε ^ (2 * α - 2) * ε ^ (2 - 2 * α)) * Real.log (‖u₀ - u_star‖ / ε) := by ring
            _ = 2 * Real.log (‖u₀ - u_star‖ / ε) := by
                  rw [hβ_inv, div_self (sq_pos_of_pos h.mu_pos).ne', hε_inv]; ring
        rwa [hid] at hmul
      have h1r_exp : (1 - r) ^ N ≤ (ε / ‖u₀ - u_star‖) ^ 2 := by
        have h1 : 1 - r ≤ Real.exp (-r) := by linarith [Real.add_one_le_exp (-r)]
        calc (1 - r) ^ N ≤ (Real.exp (-r)) ^ N := pow_le_pow_left₀ h1r_nonneg h1 N
          _ = Real.exp (-((N : ℝ) * r)) := by rw [← Real.exp_nat_mul]; congr 1; ring
          _ ≤ Real.exp (-(2 * Real.log (‖u₀ - u_star‖ / ε))) :=
              Real.exp_le_exp.mpr (by linarith)
          _ = (Real.exp (Real.log (‖u₀ - u_star‖ / ε))) ^ (-2 : ℝ) := by
              rw [← Real.exp_mul]; congr 1; ring
          _ = (ε / ‖u₀ - u_star‖) ^ 2 := by
              rw [Real.exp_log (div_pos hR_pos hε.1),
                Real.rpow_neg (div_nonneg hR_pos.le hε.1.le),
                Real.rpow_two, div_pow, inv_div, div_pow]
      have hN_le_ε : ‖gradientDescentIterate f τ u₀ N - u_star‖ ≤ ε := by
        have hN_sq : ‖gradientDescentIterate f τ u₀ N - u_star‖ ^ 2 ≤ ε ^ 2 := by
          calc ‖gradientDescentIterate f τ u₀ N - u_star‖ ^ 2
              ≤ (1 - r) ^ N * ‖u₀ - u_star‖ ^ 2 := (hind N le_rfl).2
            _ ≤ (ε / ‖u₀ - u_star‖) ^ 2 * ‖u₀ - u_star‖ ^ 2 :=
                mul_le_mul_of_nonneg_right h1r_exp (sq_nonneg _)
            _ = ε ^ 2 := by field_simp [hR_pos.ne']
        exact le_of_sq_le_sq hN_sq hε.1.le
      exact not_le_of_gt (hgt N le_rfl) hN_le_ε
    · push Not at hreg
      have hα1 : α = 1 := le_antisymm h.alpha_le_one hreg.1
      have hgrad0 : gradient f u_star = 0 :=
        gradient_strongConvexMinimizer_eq_zero h.mu_pos h.strongConvexOn h.contDiff
      have hsc : μ * ‖u₀ - u_star‖ ^ 2 ≤ ⟪gradient f u₀, u₀ - u_star⟫_ℝ := by
        have h1 := h.inner_sub_ge u_star u₀
        rwa [hgrad0, sub_zero] at h1
      have hholder : ‖gradient f u₀‖ ≤ β * ‖u₀ - u_star‖ := by
        have h1 : ‖gradient f u₀ - gradient f u_star‖ ≤ β * ‖u₀ - u_star‖ ^ α :=
          h.locallyHolderUniform.apply_le hu₀
        rw [hgrad0, sub_zero] at h1
        have h2 : ‖gradient f u₀‖ ≤ β * ‖u₀ - u_star‖ ^ (1 : ℝ) := by
          simpa only [hα1] using h1
        simpa only [Real.rpow_one] using h2
      have hμ_le_β : μ ≤ β := by
        have hinner_le : ⟪gradient f u₀, u₀ - u_star⟫_ℝ ≤ ‖gradient f u₀‖ * ‖u₀ - u_star‖ :=
          real_inner_le_norm _ _
        have hsq_le : μ * ‖u₀ - u_star‖ ^ 2 ≤ β * ‖u₀ - u_star‖ ^ 2 := by
          calc μ * ‖u₀ - u_star‖ ^ 2 ≤ ‖gradient f u₀‖ * ‖u₀ - u_star‖ := hsc.trans hinner_le
            _ ≤ (β * ‖u₀ - u_star‖) * ‖u₀ - u_star‖ :=
                mul_le_mul_of_nonneg_right hholder (norm_nonneg _)
            _ = β * ‖u₀ - u_star‖ ^ 2 := by ring
        exact le_of_mul_le_mul_right hsq_le (sq_pos_of_pos hR_pos0)
      have hμβ : μ = β := le_antisymm hμ_le_β hreg.2
      have heq : α = 1 ∧ μ = β := ⟨hα1, hμβ⟩
      refine ⟨‖u₀ - u_star‖ / Real.exp 1, div_pos hR_pos0 (Real.exp_pos 1), fun ε hε ↦ ?_⟩
      dsimp only
      have h1_lt_div : Real.exp 1 < ‖u₀ - u_star‖ / ε := by
        rw [lt_div_iff₀ hε.1]
        have h2 := (lt_div_iff₀ (Real.exp_pos 1)).mp hε.2
        linarith
      have hlog_gt : 1 < Real.log (‖u₀ - u_star‖ / ε) := by
        rw [← Real.log_exp 1]
        exact Real.log_lt_log (Real.exp_pos 1) h1_lt_div
      have hN_pos : 0 < ⌈(2 * β ^ 2 / μ ^ 2) * Real.log (‖u₀ - u_star‖ / ε) *
          ε ^ (2 * α - 2)⌉₊ := by
        refine Nat.ceil_pos.mpr ?_
        rw [hα1, hμβ]
        have h20 : (2 : ℝ) * 1 - 2 = 0 := by norm_num
        rw [h20, Real.rpow_zero, mul_one, mul_div_cancel_right₀ _ (sq_pos_of_pos h.beta_pos).ne']
        linarith
      exact ⟨1, Nat.one_le_iff_ne_zero.mpr hN_pos.ne',
        gradientDescent_refined_eq_case h heq hu₀ hε.1⟩

end RefinedComplexity

end Papers.arxiv_2505_03506
